
// Go-to-JavaScript compiler + runtime. Standalone: lexer, parser, generator and runtime.
const CC = (function(){
class CError extends Error { constructor(m, line){ super(m); this.line = line || 0; this.isCE = true; } }
const PRIM = new Set('bool byte char decimal double float int long object sbyte short string uint ulong ushort void'.split(' '));
const INTS = new Set(['sbyte', 'byte', 'short', 'ushort', 'int', 'uint']);
const BIGS = new Set(['long', 'ulong', 'BigInteger']);
const FLTS = new Set(['float', 'double', 'decimal']);
const isNumT = t => INTS.has(t) || BIGS.has(t) || FLTS.has(t);
const isIntT = t => INTS.has(t) || BIGS.has(t);
const isBigT = t => BIGS.has(t);
const isFltT = t => FLTS.has(t);
const unn = t => t && t.length > 1 && t.endsWith('?') ? t.slice(0, -1) : t;
const isNullable = t => t && t.length > 1 && t.endsWith('?');
function splitTop(s){
  const r = []; let d = 0, cur = '';
  for(const c of s){ if(c === '<' || c === '(' || c === '[') d++; else if(c === '>' || c === ')' || c === ']') d--; if(c === ',' && d === 0){ r.push(cur); cur = ''; } else cur += c; }
  r.push(cur); return r;
}
const gpc = new Map();
function gp(t){
  let r = gpc.get(t); if(r) return r;
  r = {n: t, a: []}; const i = t.indexOf('<');
  if(i > 0 && t.endsWith('>') && t[0] !== '(') r = {n: t.slice(0, i), a: splitTop(t.slice(i + 1, -1))};
  gpc.set(t, r); return r;
}
const isArr = t => t.length > 2 && t.endsWith(']');
const elemOf = t => t.slice(0, t.lastIndexOf('['));
const arrRank = t => { const s = t.slice(t.lastIndexOf('[')); return s.length - 1; };
const isTup = t => t[0] === '(';
function tupEls(t){
  return splitTop(t.slice(1, -1)).map(s => {
    s = s.trim(); let d = 0, sp = -1;
    for(let i = 0; i < s.length; i++){ const c = s[i]; if('<(['.includes(c)) d++; else if('>)]'.includes(c)) d--; else if(c === ' ' && d === 0) sp = i; }
    return sp < 0 ? {t: s, n: null} : {t: s.slice(0, sp), n: s.slice(sp + 1)};
  });
}
const mkTup = ts => '(' + ts.join(',') + ')';
const mkFn = (ps, r) => 'Func<' + ps.concat([r]).join(',') + '>';
const isFn = t => t && t.startsWith('Func<');
const fnParts = t => { const a = gp(t).a; return {ps: a.slice(0, -1), r: a[a.length - 1]}; };
function subst(t, map){
  if(!map || !map.size) return t;
  return t.replace(/[A-Za-z_][A-Za-z_0-9]*/g, m => map.has(m) ? map.get(m) : m);
}
function unify(pat, act, b, tvs){ // bind type variables (names in tvs) of pat against act
  if(!pat || !act) return;
  if(tvs.has(pat)){ if(!b.has(pat) || b.get(pat) === 'object' || b.get(pat) === 'null') b.set(pat, act === 'null' ? 'object' : act); return; }
  if(pat.endsWith('?')) return unify(pat.slice(0, -1), unn(act), b, tvs);
  if(isArr(pat)){ if(isArr(act)) unify(elemOf(pat), elemOf(act), b, tvs); return; }
  if(isTup(pat)){ if(isTup(act)){ const p = tupEls(pat), a = tupEls(act); p.forEach((x, i) => a[i] && unify(x.t, a[i].t, b, tvs)); } return; }
  const gpp = gp(pat);
  if(gpp.a.length){ const ga = gp(act); if(ga.a.length === gpp.a.length) gpp.a.forEach((x, i) => unify(x, ga.a[i], b, tvs)); else if(gpp.n === 'IEnumerable' || gpp.n === 'List'){ const e = elemOfIter(act); if(e) unify(gpp.a[0], e, b, tvs); } }
}
function elemOfIter(t){
  if(t === 'string') return 'char'; if(isArr(t)) return elemOf(t);
  const g = gp(t);
  if(['List', 'IEnumerable', 'HashSet', 'Queue', 'Stack', 'SortedSet', 'LinkedList', 'IList', 'ICollection', 'ISet', 'IReadOnlyList', 'IQueryable', 'Span', 'Memory'].includes(g.n) && g.a.length === 1) return g.a[0];
  if(['Dictionary', 'SortedDictionary', 'SortedList', 'IDictionary'].includes(g.n) && g.a.length === 2) return 'KeyValuePair<' + g.a.join(',') + '>';
  if(g.n === 'IGrouping' && g.a.length === 2) return g.a[1];
  return null;
}
const ALIAS = {String: 'string', Int32: 'int', Int64: 'long', Double: 'double', Boolean: 'bool', Char: 'char', Object: 'object', Byte: 'byte', Int16: 'short', UInt32: 'uint', UInt64: 'ulong', Single: 'float', Decimal: 'decimal', SByte: 'sbyte', UInt16: 'ushort', IList: 'List', ICollection: 'List', IReadOnlyList: 'List', IReadOnlyCollection: 'List', IDictionary: 'Dictionary', IReadOnlyDictionary: 'Dictionary', ISet: 'HashSet', IQueryable: 'IEnumerable', Exception: 'Exception'};
const NUMNAMES = new Set(['int', 'long', 'short', 'byte', 'sbyte', 'uint', 'ulong', 'ushort', 'float', 'double', 'decimal']);

// ---- library type descriptions: types of members only; behavior lives in the runtime ----
// entry: 'ret' | ['ret', argHint...] ; props: 'type'
const LIB = {
  string: {p: {Length: 'int'}, m: {Substring: 'string', IndexOf: 'int', LastIndexOf: 'int', IndexOfAny: 'int', Contains: 'bool', StartsWith: 'bool', EndsWith: 'bool', ToUpper: 'string', ToLower: 'string', ToUpperInvariant: 'string', ToLowerInvariant: 'string', Trim: 'string', TrimStart: 'string', TrimEnd: 'string', Split: 'string[]', Replace: 'string', Insert: 'string', Remove: 'string', PadLeft: 'string', PadRight: 'string', ToCharArray: 'char[]', CompareTo: 'int', Equals: 'bool', ToString: 'string', GetHashCode: 'int', Normalize: 'string', Clone: 'string', GetType: 'Type', CompareOrdinal: 'int', EnumerateRunes: 'IEnumerable<char>'}, idx: 'char'},
  List: {tp: ['T'], p: {Count: 'int', Capacity: 'int'}, m: {Add: 'void', AddRange: 'void', Insert: 'void', InsertRange: 'void', Remove: 'bool', RemoveAt: 'void', RemoveAll: ['int', 'Func<T,bool>'], RemoveRange: 'void', Clear: 'void', Contains: 'bool', IndexOf: 'int', LastIndexOf: 'int', Sort: ['void', 'Func<T,T,int>'], Reverse: 'void', Find: ['T', 'Func<T,bool>'], FindAll: ['List<T>', 'Func<T,bool>'], FindIndex: ['int', 'Func<T,bool>'], FindLast: ['T', 'Func<T,bool>'], FindLastIndex: ['int', 'Func<T,bool>'], Exists: ['bool', 'Func<T,bool>'], TrueForAll: ['bool', 'Func<T,bool>'], ForEach: ['void', 'Func<T,void>'], ToArray: 'T[]', GetRange: 'List<T>', CopyTo: 'void', BinarySearch: 'int', ConvertAll: ['List<R>', 'Func<T,R>'], AsReadOnly: 'List<T>', ToString: 'string', Equals: 'bool', GetHashCode: 'int', TrimExcess: 'void', EnsureCapacity: 'int', GetType: 'Type'}, idx: 'T'},
  Dictionary: {tp: ['K', 'V'], p: {Count: 'int', Keys: 'List<K>', Values: 'List<V>'}, m: {Add: 'void', TryGetValue: 'bool', ContainsKey: 'bool', ContainsValue: 'bool', Remove: 'bool', Clear: 'void', TryAdd: 'bool', GetValueOrDefault: 'V', ToString: 'string', EnsureCapacity: 'int', GetType: 'Type'}, idx: 'V', ik: 'K'},
  HashSet: {tp: ['T'], p: {Count: 'int'}, m: {Add: 'bool', Contains: 'bool', Remove: 'bool', Clear: 'void', UnionWith: 'void', IntersectWith: 'void', ExceptWith: 'void', SymmetricExceptWith: 'void', IsSubsetOf: 'bool', IsSupersetOf: 'bool', IsProperSubsetOf: 'bool', IsProperSupersetOf: 'bool', Overlaps: 'bool', SetEquals: 'bool', RemoveWhere: ['int', 'Func<T,bool>'], TryGetValue: 'bool', ToString: 'string', GetType: 'Type'}},
  Queue: {tp: ['T'], p: {Count: 'int'}, m: {Enqueue: 'void', Dequeue: 'T', Peek: 'T', TryDequeue: 'bool', TryPeek: 'bool', Clear: 'void', Contains: 'bool', ToArray: 'T[]', ToString: 'string', GetType: 'Type'}},
  Stack: {tp: ['T'], p: {Count: 'int'}, m: {Push: 'void', Pop: 'T', Peek: 'T', TryPop: 'bool', TryPeek: 'bool', Clear: 'void', Contains: 'bool', ToArray: 'T[]', ToString: 'string', GetType: 'Type'}},
  LinkedList: {tp: ['T'], p: {Count: 'int', First: 'LinkedListNode<T>', Last: 'LinkedListNode<T>'}, m: {AddFirst: 'LinkedListNode<T>', AddLast: 'LinkedListNode<T>', RemoveFirst: 'void', RemoveLast: 'void', Remove: 'bool', Contains: 'bool', Clear: 'void', Find: 'LinkedListNode<T>', ToString: 'string'}},
  LinkedListNode: {tp: ['T'], p: {Value: 'T', Next: 'LinkedListNode<T>', Previous: 'LinkedListNode<T>'}, m: {}},
  PriorityQueue: {tp: ['E', 'P'], p: {Count: 'int'}, m: {Enqueue: 'void', Dequeue: 'E', Peek: 'E', TryDequeue: 'bool', TryPeek: 'bool', Clear: 'void', EnqueueDequeue: 'E'}},
  StringBuilder: {p: {Length: 'int', Capacity: 'int'}, m: {Append: 'StringBuilder', AppendLine: 'StringBuilder', AppendFormat: 'StringBuilder', Insert: 'StringBuilder', Remove: 'StringBuilder', Replace: 'StringBuilder', Clear: 'StringBuilder', ToString: 'string', Equals: 'bool', GetType: 'Type'}, idx: 'char'},
  KeyValuePair: {tp: ['K', 'V'], p: {Key: 'K', Value: 'V'}, m: {ToString: 'string', Deconstruct: 'void'}},
  Random: {p: {}, m: {Next: 'int', NextDouble: 'double', NextInt64: 'long', NextBytes: 'void', NextSingle: 'float'}},
  Stopwatch: {p: {ElapsedMilliseconds: 'long', Elapsed: 'TimeSpan', IsRunning: 'bool', ElapsedTicks: 'long'}, m: {Start: 'void', Stop: 'void', Reset: 'void', Restart: 'void'}},
  TimeSpan: {p: {TotalMilliseconds: 'double', TotalSeconds: 'double', TotalMinutes: 'double', TotalHours: 'double', TotalDays: 'double', Milliseconds: 'int', Seconds: 'int', Minutes: 'int', Hours: 'int', Days: 'int', Ticks: 'long'}, m: {ToString: 'string'}},
  DateTime: {p: {Year: 'int', Month: 'int', Day: 'int', Hour: 'int', Minute: 'int', Second: 'int', Millisecond: 'int', DayOfWeek: 'DayOfWeek', DayOfYear: 'int', Date: 'DateTime', Ticks: 'long', TimeOfDay: 'TimeSpan'}, m: {ToString: 'string', AddDays: 'DateTime', AddHours: 'DateTime', AddMinutes: 'DateTime', AddSeconds: 'DateTime', AddMonths: 'DateTime', AddYears: 'DateTime', AddMilliseconds: 'DateTime', Subtract: 'TimeSpan', CompareTo: 'int', ToShortDateString: 'string', ToLongDateString: 'string', ToShortTimeString: 'string', ToLongTimeString: 'string'}},
  Type: {p: {Name: 'string', FullName: 'string'}, m: {ToString: 'string', GetHashCode: 'int'}},
  Exception: {p: {Message: 'string', InnerException: 'Exception', StackTrace: 'string', Source: 'string', HResult: 'int', Data: 'Dictionary<object,object>'}, m: {ToString: 'string', GetType: 'Type', GetBaseException: 'Exception'}},
  object: {p: {}, m: {ToString: 'string', Equals: 'bool', GetHashCode: 'int', GetType: 'Type'}},
  Lazy: {tp: ['T'], p: {Value: 'T', IsValueCreated: 'bool'}, m: {}},
  IGrouping: {tp: ['K', 'T'], p: {Key: 'K'}, m: {}},
  IEnumerator: {tp: ['T'], p: {Current: 'T'}, m: {MoveNext: 'bool', Reset: 'void', Dispose: 'void'}},
  Regex: {p: {}, m: {IsMatch: 'bool', Replace: 'string', Match: 'Match', Matches: 'List<Match>', Split: 'string[]'}},
  Match: {p: {Success: 'bool', Value: 'string', Index: 'int', Length: 'int', Groups: 'List<Group>'}, m: {}},
  Group: {p: {Value: 'string', Success: 'bool', Index: 'int', Length: 'int'}, m: {}},
  Guid: {p: {}, m: {ToString: 'string'}},
  Task: {p: {Result: 'object', IsCompleted: 'bool'}, m: {Wait: 'void'}},
  CancellationToken: {p: {}, m: {}},
  Thread: {p: {}, m: {Start: 'void', Join: 'void'}},
  Array: {p: {Length: 'int', Rank: 'int'}, m: {GetLength: 'int', Clone: 'object', GetUpperBound: 'int', GetLowerBound: 'int'}},
  BigInteger: {p: {IsZero: 'bool', Sign: 'int', IsEven: 'bool'}, m: {ToString: 'string', Equals: 'bool', CompareTo: 'int'}},
};
LIB.ConsoleWriter = {p: {}, m: {WriteLine: 'void', Write: 'void', Flush: 'void', ReadLine: 'string', ReadToEnd: 'string', Read: 'int'}};
LIB.ConsoleKeyInfo = {p: {Key: 'int', KeyChar: 'char'}, m: {}};
LIB.SortedDictionary = LIB.SortedList = Object.assign({}, LIB.Dictionary);
LIB.SortedSet = Object.assign({}, LIB.HashSet, {p: Object.assign({Min: 'T', Max: 'T'}, LIB.HashSet.p), m: Object.assign({GetViewBetween: 'SortedSet<T>'}, LIB.HashSet.m)});
LIB.Dictionary.m.EnsureCapacity = 'int';
LIB.IEnumerable = {tp: ['T'], p: {}, m: {GetEnumerator: 'IEnumerator<T>'}};
LIB.ReadOnlySpan = LIB.Span = {tp: ['T'], p: {Length: 'int'}, m: {}};
const EXC = {Exception: null, SystemException: 'Exception', ArgumentException: 'SystemException', ArgumentNullException: 'ArgumentException', ArgumentOutOfRangeException: 'ArgumentException', InvalidOperationException: 'SystemException', NotImplementedException: 'SystemException', NotSupportedException: 'SystemException', FormatException: 'SystemException', DivideByZeroException: 'ArithmeticException', ArithmeticException: 'SystemException', OverflowException: 'ArithmeticException', IndexOutOfRangeException: 'SystemException', KeyNotFoundException: 'SystemException', NullReferenceException: 'SystemException', InvalidCastException: 'SystemException', StackOverflowException: 'SystemException', OutOfMemoryException: 'SystemException', ObjectDisposedException: 'InvalidOperationException', TimeoutException: 'SystemException', IOException: 'SystemException', FileNotFoundException: 'IOException', DirectoryNotFoundException: 'IOException', UnauthorizedAccessException: 'SystemException', RankException: 'SystemException', ApplicationException: 'Exception', AggregateException: 'Exception', OperationCanceledException: 'SystemException', EndOfStreamException: 'IOException', ArrayTypeMismatchException: 'SystemException', TaskCanceledException: 'OperationCanceledException', NotFiniteNumberException: 'ArithmeticException', InsufficientMemoryException: 'OutOfMemoryException', PlatformNotSupportedException: 'NotSupportedException'};
for(const e in EXC){ if(!LIB[e]) LIB[e] = LIB.Exception; }
const STATIC_TYPES = new Set(['Math', 'Console', 'Convert', 'String', 'Char', 'Int32', 'Int64', 'Double', 'Boolean', 'Array', 'Environment', 'Enumerable', 'Enum', 'DateTime', 'TimeSpan', 'Thread', 'Task', 'GC', 'Guid', 'Path', 'File', 'Interlocked', 'Marshal', 'Buffer', 'BitConverter', 'Comparer', 'EqualityComparer', 'Tuple', 'Regex', 'Stopwatch', 'Random', 'Decimal', 'Single', 'BigInteger', 'Activator', 'Debug', 'Trace', 'Volatile', 'Monitor', 'Process', 'CultureInfo', 'StringComparer', 'Nullable', 'Object', 'Byte', 'SByte', 'Int16', 'UInt16', 'UInt32', 'UInt64', 'Version', 'Timeout', 'Unsafe', 'Parallel', 'ArrayPool', 'Math', 'MathF', 'Lazy', 'ThreadPool', 'Delegate', 'AppDomain', 'RuntimeInformation', 'Stream', 'TextWriter', 'GCSettings', 'Directory']);
const NAMESPACES = new Set(['System', 'Collections', 'Generic', 'Linq', 'Text', 'IO', 'Threading', 'Tasks', 'Diagnostics', 'Globalization', 'Numerics', 'Runtime', 'InteropServices', 'RegularExpressions', 'Specialized', 'ComponentModel', 'Reflection', 'Concurrent', 'Security', 'Cryptography', 'Net', 'Linq', 'Immutable', 'Serialization', 'CompilerServices']);
const JSRES = new Set('Object Array Math Number String Boolean BigInt Symbol Map Set Error Date Function JSON Promise Proxy Reflect NaN Infinity undefined arguments eval var let function delete typeof void with yield await new instanceof in of enum export import debugger super extends static null true false this class const default case switch while do for if else return throw try catch finally break continue'.split(' '));
const HOOKS = new Set(['Equals', 'GetHashCode', 'ToString', 'CompareTo', 'Dispose', 'GetEnumerator', 'MoveNext', 'Reset', 'Compare']);
const OPNAMES = {'+': 'Add', '-': 'Sub', '*': 'Mul', '/': 'Div', '%': 'Mod', '==': 'Eq', '!=': 'Ne', '<': 'Lt', '>': 'Gt', '<=': 'Le', '>=': 'Ge', '!': 'Not', '~': 'Compl', '&': 'And', '|': 'Or', '^': 'Xor', '<<': 'Shl', '>>': 'Shr', '++': 'Inc', '--': 'Dec', 'true': 'True', 'false': 'False', '$conv': 'Conv'};
class Gen {
  constructor(){
    this.types = new Map(); this.alias = new Map(); this.ext = new Map(); this.line = 0; this.cnt = 0;
    this.anon = new Map(); this.anonSig = new Map(); this.o = {}; this.fn = null; this.sc = []; this.cls = null; this.isStatic = false; this.tvars = new Set(); this.brk = []; this.enums = [];
  }
  err(m, n){ throw new CError(m, (n && n.line) || this.line); }
  uid(p){ return (p || '$t') + (++this.cnt); }
  // ---- type helpers ----
  normT(t){
    if(t == null) return t;
    if(t[0] === '('){ return '(' + tupEls(t).map(e => this.normT(e.t) + (e.n ? ' ' + e.n : '')).join(',') + ')'; }
    if(isArr(t)){ const i = t.lastIndexOf('['); return this.normT(t.slice(0, i)) + t.slice(i); }
    if(t.length > 1 && t.endsWith('?')) return this.normT(t.slice(0, -1)) + '?';
    const g = gp(t); let n = g.n; const a = g.a.map(x => this.normT(x));
    const al = this.alias.get(n);
    if(al){ // user alias / delegate
      if(al.tps.length){ const m = new Map(al.tps.map((x, i) => [x, a[i]])); return this.normT(subst(al.t, m)); }
      return this.normT(al.t);
    }
    if(ALIAS[n]) n = ALIAS[n];
    if(n === 'Action') return mkFn(a, 'void');
    if(n === 'Predicate') return mkFn(a, 'bool');
    if(n === 'Comparison') return mkFn([a[0], a[0]], 'int');
    if(n === 'Converter') return mkFn([a[0]], a[1]);
    if(n === 'Task' || n === 'ValueTask') return a.length ? a[0] : 'void';
    if(n === 'IComparer' || n === 'Comparer') return a.length ? mkFn([a[0], a[0]], 'int') : n;
    if(n === 'ValueTuple' || n === 'Tuple') return mkTup(a);
    if(n === 'Nullable' && a.length) return a[0] + '?';
    if(n === 'IEnumerable' && a.length === 0) return 'IEnumerable<object>';
    return a.length ? n + '<' + a.join(',') + '>' : n;
  }
  info(t){ if(!t) return null; const n = gp(unn(t)).n; return this.types.get(n) || null; }
  isTV(t){ return this.tvars.has(unn(t)) || (t && isArr(t) && this.tvars.has(elemOf(t))); }
  isStructT(t){ const i = this.info(t); return !!i && i.kind === 'struct'; }
  isEnumT(t){ const i = this.info(t); return !!i && i.kind === 'enum'; }
  isRefT(t){ if(!t) return false; t = unn(t); if(t === 'string' || t === 'object' || isArr(t) || isFn(t)) return true; if(isNumT(t) || t === 'bool' || t === 'char' || isTup(t)) return false; const i = this.info(t); if(i) return i.kind !== 'struct' && i.kind !== 'enum'; return true; }
  under(t){ // numeric view of enums
    if(!t) return t; const u = unn(t); const i = this.types.get(u); if(i && i.kind === 'enum') return i.under || 'int'; return t;
  }
  defv(t){
    t = this.normT(t); const n = unn(t);
    if(isNullable(t)) return 'null';
    if(n === 'bool') return 'false'; if(n === 'char') return '"\\0"';
    if(BIGS.has(n)) return '0n'; if(isNumT(n)) return '0';
    if(this.isEnumT(n)) return '0';
    if(this.isStructT(n)) return `new ${this.info(n).js}()`;
    if(isTup(n)) return '[' + tupEls(n).map(e => this.defv(e.t)).join(',') + ']';
    return 'null';
  }
  // ---- collection of declarations ----
  mkInfo(d, outer){
    const i = {name: d.name, kind: d.k === 'enum' ? 'enum' : d.kind, tps: d.tps || [], decl: d, outer, fields: new Map(), props: new Map(), methods: new Map(), ctors: [], indexers: [], ops: [], baseT: null, ifaces: [], sctor: null, under: null, items: null, flags: false, cons: d.cons || {}};
    i.js = JSRES.has(d.name) ? d.name + '$' : d.name; return i;
  }
  register(d, outer, out){
    if(d.k === 'alias'){ this.alias.set(d.name, {tps: [], t: d.t}); return; }
    if(d.k === 'delegate'){ this.alias.set(d.name, {tps: d.tps, t: null, d}); return; }
    const info = this.mkInfo(d, outer);
    if(this.types.has(d.name) && !(LIB[d.name])) this.err(`CS0101: The namespace '<global namespace>' already contains a definition for '${d.name}'`, d);
    this.types.set(d.name, info); out.push(info);
    if(d.k === 'class') for(const m of d.members) if(m.k === 'class' || m.k === 'enum' || m.k === 'delegate') this.register(m, info, out);
  }
  collect(prog){
    const infos = [];
    for(const d of prog.decls) this.register(d, null, infos);
    // delegates need normalized types
    for(const [n, al] of this.alias){ if(al.d){ const d = al.d; al.t = mkFn(d.params.map(p => p.t), d.ret); } }
    for(const a of this.alias.values()){ if(a.d){ const saved = a.t; a.t = saved; } }
    for(const i of infos) this.fill(i);
    this.mangle(infos); return infos;
  }
  constEval(e, env){
    switch(e.k){
      case 'lit': return typeof e.v === 'bigint' ? Number(e.v) : e.v;
      case 'paren': return this.constEval(e.x, env);
      case 'id': if(env && env.has(e.n)) return env.get(e.n); break;
      case 'un': { const v = this.constEval(e.x, env); if(v === undefined) return; return e.op === '-' ? -v : e.op === '~' ? ~v : e.op === '+' ? v : undefined; }
      case 'bin': { const a = this.constEval(e.l, env), b = this.constEval(e.r, env); if(a === undefined || b === undefined) return; switch(e.op){ case '+': return a + b; case '-': return a - b; case '*': return a * b; case '/': return Math.trunc(a / b); case '%': return a % b; case '<<': return a << b; case '>>': return a >> b; case '|': return a | b; case '&': return a & b; case '^': return a ^ b; } break; }
      case 'mem': if(e.o.k === 'id' && this.types.has(e.o.n) && this.types.get(e.o.n).items){ const it = this.types.get(e.o.n).items.get(e.n); if(it !== undefined) return it; } break;
    }
  }
  fill(i){
    const d = i.decl;
    if(d.k === 'enum'){
      i.under = this.normT(d.under); i.items = new Map(); let next = 0; const env = i.items;
      for(const it of d.items){ let v = next; if(it.v){ v = this.constEval(it.v, env); if(v === undefined) this.err('CS0133: The expression being assigned must be constant', d); } i.items.set(it.n, v); next = v + 1; }
      i.flags = false; return;
    }
    const tv = new Set(d.tps);
    const nt = t => { const o = this.tvars; this.tvars = tv; const r = this.normT(t); this.tvars = o; return r; };
    i.tpset = tv;
    for(const b of d.bases){
      const bt = this.normT(b); const bi = this.types.get(gp(bt).n);
      if(bi && bi.kind === 'class' && !i.baseT && d.kind !== 'interface') i.baseT = bt;
      else if(bi && bi.kind === 'interface' || (!bi && !EXC.hasOwnProperty(gp(bt).n))) i.ifaces.push(bt);
      else if(!bi && EXC.hasOwnProperty(gp(bt).n)) i.baseT = bt;
      else i.ifaces.push(bt);
    }
    if(d.kind === 'interface') i.ifaces.push(...[]);
    const addM = m => { if(!i.methods.has(m.name)) i.methods.set(m.name, []); i.methods.get(m.name).push(m); };
    if(d.rec){ // positional record
      for(const p of d.rec){ const t = nt(p.t); i.props.set(p.n, {name: p.n, t, static: false, get: {auto: true}, set: {auto: true, init: true}, auto: true, cls: i, rec: true, init: null}); }
      i.recParams = d.rec.map(p => ({n: p.n, t: nt(p.t)}));
    }
    for(const m of d.members){
      this.line = m.line; const mods = m.mods || new Set();
      switch(m.k){
        case 'field': for(const v of m.vars){ const f = {name: v.n, t: nt(m.t), static: mods.has('static') || mods.has('const'), isConst: mods.has('const'), ro: mods.has('readonly'), init: v.init, cls: i, line: m.line}; if(i.fields.has(v.n) || i.props.has(v.n)) this.err(`CS0102: The type '${i.name}' already contains a definition for '${v.n}'`, m); i.fields.set(v.n, f); } break;
        case 'prop': { if(i.fields.has(m.name) || i.props.has(m.name)) this.err(`CS0102: The type '${i.name}' already contains a definition for '${m.name}'`, m); i.props.set(m.name, {name: m.name, t: nt(m.t), static: mods.has('static'), get: m.get, set: m.set, init: m.init, auto: !!(m.get && m.get.auto), cls: i, abs: mods.has('abstract') || d.kind === 'interface', line: m.line, ro: !m.set}); break; }
        case 'method': { const tps = m.tps || []; const tv2 = new Set([...tv, ...tps]); const o = this.tvars; this.tvars = tv2;
          const ps = m.params.map(p => ({n: p.n, t: this.normT(p.t), mod: p.mod === 'params' ? null : p.mod, isParams: p.mod === 'params', def: p.def}));
          const ret = this.normT(m.ret); this.tvars = o;
          addM({name: m.name, tps, ret, params: ps, static: mods.has('static'), virt: mods.has('virtual') || mods.has('abstract') || mods.has('override'), abs: mods.has('abstract') || (d.kind === 'interface' && !m.body && !m.expr), body: m.body, expr: m.expr, cls: i, ext: ps.length && m.params[0].isThis, line: m.line, isAsync: mods.has('async'), isYield: this.hasYield(m.body || m.expr)}); break; }
        case 'ctor': { const ps = m.params.map(p => ({n: p.n, t: nt(p.t), mod: p.mod === 'params' ? null : p.mod, isParams: p.mod === 'params', def: p.def})); if(mods.has('static')) i.sctor = m; else i.ctors.push({params: ps, init: m.init, body: m.body, expr: m.expr, cls: i, line: m.line, idx: i.ctors.length}); break; }
        case 'indexer': i.indexers.push({t: nt(m.t), params: m.params.map(p => ({n: p.n, t: nt(p.t)})), get: m.get, set: m.set, cls: i, idx: i.indexers.length}); break;
        case 'op': { const ps = m.params.map(p => ({n: p.n, t: nt(p.t)})); i.ops.push({op: m.op, conv: m.conv, ret: nt(m.ret), params: ps, body: m.body, expr: m.expr, cls: i, idx: i.ops.length, static: true}); break; }
      }
    }
    if(d.rec){ // synthesize record ctor
      i.ctors.push({params: i.recParams.map(p => ({n: p.n, t: p.t})), init: null, body: {k: 'block', b: i.recParams.map(p => ({k: 'expr', line: d.line, e: {k: 'asg', op: '=', line: d.line, l: {k: 'mem', o: {k: 'this', line: d.line}, n: p.n, line: d.line}, r: {k: 'id', n: p.n, line: d.line}}}))}, cls: i, line: d.line, idx: i.ctors.length, synth: true});
    }
    for(const f of i.fields.values()) if(f.static && f.isConst && f.init){ const v = this.constEval(f.init, null); if(v !== undefined) f.cv = v; }
  }
  hasYield(n){
    if(!n || typeof n !== 'object') return false;
    if(Array.isArray(n)) return n.some(x => this.hasYield(x));
    if(n.k === 'yield' || n.k === 'yieldbreak') return true;
    if(n.k === 'lambda' || n.k === 'localfn') return false;
    for(const k in n){ if(k !== 'line' && n[k] && typeof n[k] === 'object' && this.hasYield(n[k])) return true; }
    return false;
  }
  mangle(infos){
    const by = new Map();
    for(const i of infos) for(const [n, ms] of i.methods) for(const m of ms){ if(!by.has(n)) by.set(n, new Map()); const k = m.params.map(p => (p.mod || '') + p.t).join(','); by.get(n).set(k, m); }
    for(const i of infos) for(const [n, ms] of i.methods) for(const m of ms){
      const sigs = by.get(n); let js = n;
      if(sigs.size > 1){
        const k = m.params.map(p => (p.mod || '') + p.t).join(',');
        let plain = false;
        if(HOOKS.has(n)){ let best = null; for(const [kk, mm] of sigs){ if(!best || mm.params.length < best.m.params.length || mm.params.length === best.m.params.length && /object/.test(kk)) best = {k: kk, m: mm}; } plain = best.k === k; }
        if(!plain) js = n + '$' + k.replace(/[^A-Za-z0-9]+/g, '_');
      }
      if(n === 'constructor' || n === 'prototype' || n === '__proto__') js = n + '$';
      m.js = js;
      if(m.ext){ if(!this.ext.has(n)) this.ext.set(n, []); this.ext.get(n).push(m); }
    }
  }
  // ---- member lookup through class hierarchy ----
  bases(info, map){ // chain [{info, map}] starting at info itself
    const out = []; let cur = info, m = map || new Map(), guard = 0;
    while(cur && guard++ < 50){
      out.push({info: cur, map: m});
      if(!cur.baseT) break;
      const g = gp(subst(cur.baseT, m)); const bi = this.types.get(g.n); if(!bi) break;
      m = new Map(bi.tps.map((x, k) => [x, g.a[k]])); cur = bi;
    }
    return out;
  }
  ifaceList(info, map, seen){
    const out = []; seen = seen || new Set();
    const walk = (inf, m) => { for(const t of inf.ifaces){ const g = gp(subst(t, m)); if(seen.has(g.n)) continue; seen.add(g.n); const ii = this.types.get(g.n); out.push({name: g.n, t: subst(t, m), info: ii, a: g.a}); if(ii) walk(ii, new Map(ii.tps.map((x, k) => [x, g.a[k]]))); } };
    for(const b of this.bases(info, map)) walk(b.info, b.map);
    return out;
  }
  tmap(t){ const g = gp(unn(t)); const i = this.types.get(g.n); if(!i) return new Map(); return new Map(i.tps.map((x, k) => [x, g.a[k] || 'object'])); }
  allIfaceNames(info){ const s = new Set(); for(const x of this.ifaceList(info, new Map())) s.add(x.name); return [...s]; }
  findField(t, name){
    const i = this.info(t); if(!i) return null;
    for(const b of this.bases(i, this.tmap(t))){
      const f = b.info.fields.get(name); if(f) return {kind: 'field', f, t: subst(f.t, b.map), map: b.map};
      const p = b.info.props.get(name); if(p) return {kind: 'prop', f: p, t: subst(p.t, b.map), map: b.map};
    }
    for(const x of this.ifaceList(i, this.tmap(t))){ if(x.info){ const p = x.info.props.get(name); if(p) return {kind: 'prop', f: p, t: subst(p.t, new Map(x.info.tps.map((q, k) => [q, x.a[k]]))), map: new Map()}; } }
    return null;
  }
  findMethods(t, name){
    const i = this.info(t); const out = [];
    if(i){
      for(const b of this.bases(i, this.tmap(t))){ const ms = b.info.methods.get(name); if(ms) for(const m of ms) if(!out.some(o => o.m.js === m.js && o.m.params.length === m.params.length && o.m.cls !== m.cls && m.virt)) out.push({m, map: b.map}); }
      for(const x of this.ifaceList(i, this.tmap(t))){ if(x.info){ const ms = x.info.methods.get(name); if(ms) for(const m of ms) out.push({m, map: new Map(x.info.tps.map((q, k) => [q, x.a[k]]))}); } }
    }
    return out;
  }
  isSub(a, b){ // a assignable to b by inheritance
    a = unn(a); b = unn(b); if(a === b || b === 'object') return true;
    const ga = gp(a), gb = gp(b); const i = this.types.get(ga.n);
    if(i){ for(const x of this.bases(i, this.tmap(a))){ if(x.info.name === gb.n) return true; if(x.info.baseT && gp(x.info.baseT).n === gb.n) return true; } for(const x of this.ifaceList(i, this.tmap(a))) if(x.name === gb.n) return true; if(i.baseT){ let e = gp(i.baseT).n; while(e){ if(e === gb.n) return true; e = EXC[e]; } } return false; }
    let e = ga.n; while(e){ if(e === gb.n) return true; e = EXC[e]; } return false;
  }
  isExc(t){ const n = gp(unn(t)).n; if(EXC.hasOwnProperty(n)) return true; const i = this.types.get(n); if(!i) return false; return this.bases(i, new Map()).some(b => b.info.baseT && EXC.hasOwnProperty(gp(b.info.baseT).n)); }
  // ---- emission ----
  emitProgram(prog){
    const infos = this.collect(prog); let out = '';
    // enums
    for(const i of infos){ if(i.kind === 'enum'){ out += `const ${i.js} = $enum(${JSON.stringify(i.name)}, {${[...i.items].map(([k, v]) => JSON.stringify(k) + ':' + v).join(',')}}, ${i.decl.attrs && i.decl.attrs.includes('Flags')});\n`; } }
    const cls = infos.filter(i => i.kind !== 'enum');
    // order: bases first
    const done = new Set(), order = [];
    const visit = i => { if(done.has(i)) return; done.add(i); if(i.baseT){ const b = this.types.get(gp(i.baseT).n); if(b) visit(b); } order.push(i); };
    cls.forEach(visit);
    const statics = [];
    for(const i of order) out += this.emitClass(i, statics);
    // top-level statements -> Program.Main
    let entry = null;
    if(prog.stmts.length){
      const top = {name: '$Program', kind: 'class', tps: [], decl: {k: 'class', members: [], tps: [], bases: [], line: 1}, fields: new Map(), props: new Map(), methods: new Map(), ctors: [], indexers: [], ops: [], baseT: null, ifaces: [], js: '$Program', tpset: new Set()};
      const lfs = prog.stmts.filter(s => s.k === 'localfn'); const rest = prog.stmts.filter(s => s.k !== 'localfn');
      const body = {k: 'block', b: lfs.concat(rest), line: 1};
      const m = {name: 'Main', tps: [], ret: 'void', params: [], static: true, body, cls: top, js: 'Main', line: 1, topLevel: true, isYield: false};
      top.methods.set('Main', [m]); this.types.set('$Program', top);
      out += this.emitClass(top, statics); entry = '$Program.Main(null)';
    } else {
      for(const i of cls){ const ms = i.methods.get('Main'); if(ms && ms[0].static){ entry = `${i.js}.${ms[0].js}(${ms[0].params.length ? '$args' : ''})`; this.mainRet = ms[0].ret; break; } }
      if(!entry) this.err('CS5001: Program does not contain a static \'Main\' method suitable for an entry point', {line: 1});
    }
    out += statics.join('\n') + '\n';
    return out + `return ${entry};\n`;
  }
  tpScope(info, extra){ const s = new Set(info.tpset || []); if(extra) extra.forEach(x => s.add(x)); return s; }
  emitClass(i, statics){
    const d = i.decl; this.cls = i; this.tvars = this.tpset_(i);
    let base = ''; if(i.baseT){ const bi = this.types.get(gp(i.baseT).n); base = bi ? bi.js : gp(i.baseT).n; } else base = '$Obj';
    let s = `class ${i.js} extends ${base} {\n`;
    // fields -> JS constructor
    const inst = [...i.fields.values()].filter(f => !f.static);
    const props = [...i.props.values()];
    let ctorBody = '';
    this.startFn({}, true); this.isStatic = false;
    for(const f of inst){ ctorBody += `this.${f.name} = ${f.init ? this.initCode(f.init, f.t) : this.defv(f.t)};\n`; }
    for(const p of props){ if(!p.static && p.auto){ ctorBody += `this.$${p.name} = ${p.init ? this.initCode(p.init, p.t) : this.defv(p.t)};\n`; } }
    const fcode = this.endFn(); if(fcode.hoist) ctorBody = fcode.hoist + ctorBody;
    s += `constructor(){ super();\n${ctorBody}}\n`;
    // constructors
    const ctors = i.ctors.slice();
    if(!ctors.length && i.kind !== 'interface'){ ctors.push({params: [], init: null, body: {k: 'block', b: []}, cls: i, idx: 0, implicit: true, line: d.line}); }
    i.ctorList = ctors;
    for(const c of ctors) s += this.emitCtor(i, c);
    // methods
    for(const [n, ms] of i.methods) for(const m of ms){ if(m.abs && !m.body && !m.expr) continue; if(!m.body && !m.expr) continue; s += this.emitMethod(i, m); }
    for(const p of props){ s += this.emitProp(i, p, statics); }
    for(const ix of i.indexers) s += this.emitIndexer(i, ix);
    for(const o of i.ops) s += this.emitOp(i, o);
    if(i.kind === 'struct' || d.rec) s += this.emitClone(i);
    if(d.rec) s += this.emitRecord(i);
    else if(i.kind === 'struct') s += this.emitStructEq(i);
    s += '}\n';
    s += `${i.js}.$n = ${JSON.stringify(i.name)}; ${i.js}.$ifs = new Set(${JSON.stringify(this.allIfaceNames(i))});\n`;
    for(const [k, v] of Object.entries({struct: i.kind === 'struct'})) if(v) s += `${i.js}.$struct = true;\n`;
    // statics
    for(const f of i.fields.values()) if(f.static){ this.startFn({}, true); this.isStatic = true; const c = f.init ? this.initCode(f.init, f.t) : this.defv(f.t); const fc = this.endFn(); statics.push(`${fc.hoist ? '' : ''}${i.js}.${f.name} = ${fc.hoist ? `(()=>{${fc.hoist} return ${c};})()` : c};`); }
    for(const p of props) if(p.static && p.auto){ this.startFn({}, true); this.isStatic = true; const c = p.init ? this.initCode(p.init, p.t) : this.defv(p.t); this.endFn(); statics.push(`${i.js}.$${p.name} = ${c};`); }
    if(i.sctor){ const c = this.fnBody({params: [], static: true, ret: 'void', body: i.sctor.body, cls: i}, true); statics.push(`(()=>{${c}})();`); }
    return s;
  }
  tpset_(i){ const s = new Set(); let c = i; while(c){ (c.tpset || []).forEach(x => s.add(x)); c = c.outer; } return s; }
  initCode(e, t){ if(e.k === 'arrlit') return this.arrLit(e, t).c; return this.cv(this.ex(e, t), t, e); }
  paramList(ps){ return ps.map(p => this.jsn(p.n)).join(', '); }
  jsn(n){ return JSRES.has(n) ? n + '$' : n; }
  emitCtor(i, c){
    const name = `$c${i.js}_${c.idx}`; this.cls = i; this.isStatic = false; this.tvars = this.tpset_(i);
    this.startFn({}, false); this.pushScope();
    for(const p of c.params) this.declare(p.n, p.t, p.mod);
    let pre = '';
    const bi = i.baseT ? this.types.get(gp(i.baseT).n) : null;
    if(c.init){
      if(c.init.kind === 'this'){ const r = this.resolveCtor(i, c.init.args, c.line, new Map(), true); pre = `this.${`$c${i.js}_${r.ctor.idx}`}(${r.args});\n`; }
      else if(bi){ const r = this.resolveCtor(bi, c.init.args, c.line, this.tmap(i.baseT), true); pre = `this.$c${bi.js}_${r.ctor.idx}(${r.args});\n`; }
      else if(i.baseT){ pre = `this.$cException_${c.init.args.length}(${c.init.args.map(a => this.ex(a.e).c).join(', ')});\n`; }
      else if(c.init.args.length) this.err(`CS1729: 'object' does not contain a constructor that takes ${c.init.args.length} arguments`, c);
    } else if(bi){ // implicit base()
      const dc = this.defaultCtor(bi); if(dc) pre = `this.$c${bi.js}_${dc.idx}();\n`;
    }
    let body = '';
    if(c.body){ body = this.blockInner(c.body.b); }
    this.popScope(); const f = this.endFn();
    const ret = '\nreturn this;\n';
    return `${name}(${this.paramList(c.params)}){\n${f.hoist}${pre}${body}${ret}}\n`;
  }
  defaultCtor(i){ const l = i.ctors.length ? i.ctors : null; if(!l) { // implicit: has an implicit $c0 if class declares none
      return {idx: 0}; }
    return l.find(c => c.params.length === 0 || c.params.every(p => p.def)) || null; }
  startFn(o, isInit){ this.fnStack = this.fnStack || []; this.fnStack.push(this.fn); this.fn = Object.assign({hoist: [], names: new Map(), rets: [], gen: false, tmpn: 0, labels: 0}, o); this.sc = this.sc.slice(0, 0).concat(isInit ? [new Map()] : []); this.fnScs = this.fnScs || []; }
  endFn(){ const f = this.fn; const hoist = f.hoist.length ? 'let ' + f.hoist.join(', ') + ';\n' : ''; this.fn = this.fnStack.pop(); return {hoist, f}; }
  fnBody(m, noWrap){ // generates the body of a method/lambda-like function; returns code
    const savedSc = this.sc; const savedBrk = this.brk; this.brk = [];
    this.startFn({retT: m.ret, gen: !!m.isYield, isLambda: false}, false); this.pushScope();
    const o = this.tvars; const mt = new Set([...this.tvars, ...(m.tps || [])]); this.tvars = mt;
    for(const p of m.params || []) this.declare(p.n, p.t, p.mod);
    let body;
    if(m.expr){ const r = this.ex(m.expr, m.ret === 'void' ? null : m.ret); body = m.ret === 'void' || m.isAsync && m.ret === 'void' ? r.c + ';\n' : `return ${this.cv(r, m.ret, m.expr)};\n`; }
    else body = this.blockInner(m.body.b);
    this.popScope(); this.tvars = o; const f = this.endFn(); this.sc = savedSc; this.brk = savedBrk;
    return f.hoist + body;
  }
  emitMethod(i, m){
    this.cls = i; this.isStatic = m.static; this.tvars = this.tpset_(i); this.line = m.line;
    const body = this.fnBody(m);
    const ps = m.ext && false ? '' : this.paramList(m.params);
    return `${m.static ? 'static ' : ''}${m.isYield ? '*' : ''}${m.js}(${ps}){\n${body}}\n`;
  }
  emitProp(i, p, statics){
    this.cls = i; this.tvars = this.tpset_(i); this.line = p.line; this.isStatic = p.static; let s = '';
    const st = p.static ? 'static ' : '';
    if(p.abs && !p.auto && !(p.get && (p.get.body || p.get.expr))) return '';
    if(p.get){
      if(p.get.auto || p.rec) s += `${st}get ${p.name}(){ return ${p.static ? i.js : 'this'}.$${p.name}; }\n`;
      else { const body = this.fnBody({params: [], ret: p.t, body: p.get.body, expr: p.get.expr, tps: []}); s += `${st}get ${p.name}(){\n${body}}\n`; }
    }
    if(p.set){
      if(p.set.auto) s += `${st}set ${p.name}(value){ ${p.static ? i.js : 'this'}.$${p.name} = value; }\n`;
      else { const body = this.fnBody({params: [{n: 'value', t: p.t}], ret: 'void', body: p.set.body, expr: p.set.expr, tps: []}); s += `${st}set ${p.name}(value){\n${body}}\n`; }
    } else if(p.auto && !p.get.expr){ s += `${st}set ${p.name}(value){ ${p.static ? i.js : 'this'}.$${p.name} = value; }\n`; }
    return s;
  }
  emitIndexer(i, ix){
    this.cls = i; this.tvars = this.tpset_(i); this.isStatic = false; let s = '';
    if(ix.get && (ix.get.body || ix.get.expr)){ const body = this.fnBody({params: ix.params, ret: ix.t, body: ix.get.body, expr: ix.get.expr}); s += `$ig${ix.idx}(${this.paramList(ix.params)}){\n${body}}\n`; }
    if(ix.set && (ix.set.body || ix.set.expr)){ const ps = ix.params.concat([{n: 'value', t: ix.t}]); const body = this.fnBody({params: ps, ret: 'void', body: ix.set.body, expr: ix.set.expr}); s += `$is${ix.idx}(${this.paramList(ps)}){\n${body}}\n`; }
    return s;
  }
  emitOp(i, o){
    this.cls = i; this.tvars = this.tpset_(i); this.isStatic = true;
    const body = this.fnBody({params: o.params, ret: o.ret, body: o.body, expr: o.expr});
    return `static $op${OPNAMES[o.op] || 'X'}${o.idx}(${this.paramList(o.params)}){\n${body}}\n`;
  }
  structFields(i){ const l = []; for(const f of i.fields.values()) if(!f.static) l.push({n: f.name, t: f.t}); for(const p of i.props.values()) if(!p.static && p.auto) l.push({n: '$' + p.name, t: p.t}); return l; }
  emitClone(i){
    const all = []; for(const b of this.bases(i, new Map()).reverse()) all.push(...this.structFields(b.info));
    return `$cl(){ const c = Object.create(${i.js}.prototype); ${all.map(f => `c.${f.n} = ${this.isStructT(f.t) ? `this.${f.n}.$cl()` : `this.${f.n}`};`).join(' ')} return c; }\n`;
  }
  emitStructEq(i){
    const fs = this.structFields(i); let s = '';
    if(!i.methods.has('Equals')) s += `Equals(o){ return o instanceof ${i.js} && ${fs.map(f => `$eq(this.${f.n}, o.${f.n})`).join(' && ') || 'true'}; }\n`;
    if(!i.methods.has('GetHashCode')) s += `GetHashCode(){ return $hashAll([${fs.map(f => 'this.' + f.n).join(', ')}]); }\n`;
    return s;
  }
  emitRecord(i){
    const fs = this.structFields(i).filter(f => !f.n.startsWith('$') || true); let s = '';
    const shown = [...i.props.values()].filter(p => !p.static && p.auto).map(p => p.name);
    if(!i.methods.has('Equals')) s += `Equals(o){ return o instanceof ${i.js} && ${fs.map(f => `$eq(this.${f.n}, o.${f.n})`).join(' && ') || 'true'}; }\n`;
    if(!i.methods.has('GetHashCode')) s += `GetHashCode(){ return $hashAll([${fs.map(f => 'this.' + f.n).join(', ')}]); }\n`;
    if(!i.methods.has('ToString')) s += `ToString(){ return ${JSON.stringify(i.name)} + " { " + [${shown.map(n => `${JSON.stringify(n)} + " = " + $str(this.${n})`).join(', ')}].join(", ") + " }"; }\n`;
    if(i.recParams) s += `Deconstruct(${i.recParams.map(p => '$o_' + p.n).join(', ')}){ ${i.recParams.map(p => `$o_${p.n}.v = this.${p.n};`).join(' ')} }\n`;
    return s;
  }
}
Object.assign(Gen.prototype, {
  ctorsOf(i){ if(i.ctors.length) return i.ctors; if(!i.impl) i.impl = {params: [], init: null, body: {k: 'block', b: []}, cls: i, idx: 0, implicit: true, line: i.decl.line}; return [i.impl]; },
  pushScope(){ this.sc.push(new Map()); },
  popScope(){ this.sc.pop(); },
  safe(n){ return JSRES.has(n) ? n + '$' : n; },
  declare(name, t, mod, hoist){
    for(const s of this.sc) if(s.has(name) && !s.get(name).fn) this.err(`CS0136: A local or parameter named '${name}' cannot be declared in this scope because that name is used in an enclosing local scope to define a local or parameter`);
    const cnt = this.fn.names.get(name) || 0; this.fn.names.set(name, cnt + 1);
    const js = cnt === 0 ? this.safe(name) : name + '$' + cnt;
    this.sc[this.sc.length - 1].set(name, {js, t, ref: mod === 'ref' || mod === 'out'});
    if(hoist) this.fn.hoist.push(js);
    return js;
  },
  lookup(name){ for(let i = this.sc.length - 1; i >= 0; i--){ const v = this.sc[i].get(name); if(v) return v; } return null; },
  tmp(){ const n = '$t' + (++this.cnt); this.fn.hoist.push(n); return n; },
  blockInner(stmts){
    const fns = [], rest = [];
    for(const s of stmts) if(s.k === 'localfn'){ const ps = s.params.map(p => ({n: p.n, t: this.normT(p.t), mod: p.mod === 'params' ? null : p.mod, isParams: p.mod === 'params', def: p.def})); this.sc[this.sc.length - 1].set(s.name, {fn: true, js: this.safe(s.name), t: null, lf: {params: ps, ret: this.normT(s.ret), tps: s.tps, node: s}}); }
    for(let i = 0; i < stmts.length; i++){
      const s = stmts[i]; this.line = s.line || this.line;
      if(s.k === 'localfn'){ fns.push(this.localFn(s)); continue; }
      if(s.k === 'using' && !s.body){ // using declaration: rest of block is the body
        const d = s.d; const code = this.stmt(d); const v = d.vars[0]; const l = this.lookup(v.n);
        const inner = this.blockInnerNoFn(stmts.slice(i + 1));
        rest.push(`${code}\ntry {\n${inner}} finally { $dispose(${l.js}); }\n`); break;
      }
      rest.push(this.stmt(s));
    }
    return fns.join('') + rest.join('');
  },
  blockInnerNoFn(stmts){ return this.blockInner(stmts); },
  localFn(s){
    const lf = this.lookup(s.name).lf; const o = this.tvars; this.tvars = new Set([...this.tvars, ...(s.tps || [])]);
    const code = this.lambdaCode(lf.params, s.body ? {block: s.body} : {expr: s.expr}, lf.ret, true, s.body ? this.hasYield(s.body) : false);
    this.tvars = o; return `const ${this.safe(s.name)} = ${code};\n`;
  },
  block(n){ this.pushScope(); const c = this.blockInner(n.b); this.popScope(); return `{\n${c}}\n`; },
  body(n){ this.pushScope(); const c = n.k === 'block' ? this.blockInner(n.b) : this.stmt(n); this.popScope(); return `{\n${c}}\n`; },
  cond(e){ const r = this.ex(e, 'bool'); const t = unn(r.t); if(t !== 'bool' && t !== 'object' && !this.isTV(t) && t !== 'dynamic') this.err(`CS0029: Cannot implicitly convert type '${r.t}' to 'bool'`, e); return r.c; },
  stmt(n){
    this.line = n.line || this.line;
    switch(n.k){
      case 'block': return this.block(n);
      case 'empty': return ';\n';
      case 'expr': { let e = n.e; if(e.k === 'post') e = {k: 'un', op: e.op, x: e.x, line: e.line}; return this.ex(e, null, true).c + ';\n'; }
      case 'decl': return this.declStmt(n);
      case 'decon': { const r = this.ex(n.init); return this.deconDecl(n.names, r) ; }
      case 'if': {
        // C#: variables declared in an if condition (out / is patterns) stay in scope after the if
        const c = this.cond(n.c); const a = this.body(n.a); let b = '';
        if(n.b && n.b.k === 'if'){ this.pushScope(); b = 'else ' + this.stmt(n.b); this.popScope(); }
        else if(n.b) b = 'else ' + this.body(n.b);
        return `if (${c}) ${a}${b}`; }
      case 'while': { this.pushScope(); const c = this.cond(n.c); this.brk.push(null); const b = this.body(n.body); this.brk.pop(); this.popScope(); return `while (${c}) ${b}`; }
      case 'do': { this.brk.push(null); const b = this.body(n.body); this.brk.pop(); return `do ${b} while (${this.cond(n.c)});\n`; }
      case 'for': {
        this.pushScope(); let init = '';
        if(n.init.length && n.init[0].k === 'decl'){ init = this.declStmt(n.init[0]).replace(/;\n$/, ''); }
        else init = n.init.map(s => this.ex(s.e, null, true).c).join(', ');
        const c = n.c ? this.cond(n.c) : ''; const u = n.upd.map(e => this.ex(e.k === 'post' ? {k: 'un', op: e.op, x: e.x, line: e.line} : e, null, true).c).join(', ');
        this.brk.push(null); const b = this.body(n.body); this.brk.pop(); this.popScope();
        return `for (${init}; ${c}; ${u}) ${b}`;
      }
      case 'foreach': return this.foreachStmt(n);
      case 'switch': return this.switchStmt(n);
      case 'break': { const t = this.brk[this.brk.length - 1]; return t ? `break ${t};\n` : 'break;\n'; }
      case 'continue': return 'continue;\n';
      case 'return': {
        const f = this.fn;
        if(f.isLambda){ if(!n.e){ return 'return;\n'; } const r = this.ex(n.e, f.retT || null); f.rets.push(r.t); return `return ${f.retT && f.retT !== 'void' && !f.inferRet ? this.cv(r, f.retT, n.e) : r.c};\n`; }
        if(!n.e){ return f.gen ? 'return;\n' : 'return;\n'; }
        if(f.retT === 'void') this.err('CS0127: Since the method returns void, a return keyword must not be followed by an object expression', n);
        const r = this.ex(n.e, f.retT); return `return ${this.cv(r, f.retT, n.e)};\n`;
      }
      case 'yield': { const et = this.fn.retT ? (elemOfIter(this.fn.retT) || 'object') : 'object'; const r = this.ex(n.e, et); return `yield ${this.cv(r, et, n.e)};\n`; }
      case 'yieldbreak': return 'return;\n';
      case 'throw': {
        if(!n.e){ const cv = this.fn.catchVar; if(!cv) this.err('CS0156: A throw statement with no arguments is not allowed outside of a catch clause', n); return `throw ${cv};\n`; }
        const r = this.ex(n.e); return `throw ${r.c};\n`;
      }
      case 'try': return this.tryStmt(n);
      case 'using': {
        this.pushScope(); let pre = '', v;
        if(n.d.k === 'decl'){ pre = this.stmt(n.d); v = this.lookup(n.d.vars[0].n).js; } else { const r = this.ex(n.d.e); v = this.tmp(); pre = `${v} = ${r.c};\n`; }
        const b = this.body(n.body); this.popScope(); return `{\n${pre}try ${b} finally { $dispose(${v}); }\n}\n`;
      }
      case 'localfn': return '';
    }
    this.err(`Unsupported statement '${n.k}'`, n);
  },
  declStmt(n){
    let out = [];
    const isConst = n.isConst;
    for(const v of n.vars){
      let t = n.t === 'var' ? null : this.normT(n.t); let code, r;
      if(v.init){
        if(v.init.k === 'arrlit' && t){ r = this.arrLit(v.init, t); }
        else r = this.ex(v.init, t);
        if(t === null){ if(r.t === 'null') this.err(`CS0815: Cannot assign <null> to an implicitly-typed variable`, n); if(r.t === 'void') this.err(`CS0815: Cannot assign void to an implicitly-typed variable`, n); t = r.t; code = r.struct ? r.c : this.cv(r, t, v.init); }
        else code = this.cv(r, t, v.init);
      } else { if(t === null) this.err(`CS0818: Implicitly-typed variables must be initialized`, n); code = this.defv(t); }
      if(r && r.fn && !n.t) {}
      const js = this.declare(v.n, t);
      out.push(`${isConst ? 'const' : 'let'} ${js} = ${code}`);
      const ent = this.lookup(v.n); if(r && r.fnInfo) ent.fnInfo = r.fnInfo;
    }
    return out.join(';\n') + ';\n';
  },
  deconDecl(names, r){ // var (a, b) = tuple
    const tmp = this.tmp(); let out = `${tmp} = ${r.c};\n`; const els = isTup(r.t) ? tupEls(r.t) : null; const kv = gp(r.t).n === 'KeyValuePair' ? gp(r.t).a : null;
    names.forEach((nm, i) => {
      const et = els ? els[i] && els[i].t : (kv ? kv[i] : 'object'); const src = els ? `${tmp}[${i}]` : kv ? `${tmp}.${i === 0 ? 'Key' : 'Value'}` : `${tmp}[${i}]`;
      if(Array.isArray(nm)) out += this.deconDecl(nm, {c: src, t: et});
      else if(nm !== '_'){ const js = this.declare(nm, et || 'object'); out += `let ${js} = ${src};\n`; }
    });
    return out;
  },
  foreachStmt(n){
    this.pushScope();
    const r = this.ex(n.e); let et = elemOfIter(r.t);
    if(!et){ const i = this.info(r.t); if(i){ const gm = this.findMethods(r.t, 'GetEnumerator')[0]; if(gm){ const ir = gm.m.ret; et = ir && gp(ir).a.length ? gp(ir).a[0] : 'object'; const ifs = this.ifaceList(i, this.tmap(r.t)).find(x => x.name === 'IEnumerable' || x.name === 'IEnumerator'); if(ifs && ifs.a[0]) et = ifs.a[0]; } else { const ifs = this.ifaceList(i, this.tmap(r.t)).find(x => x.name === 'IEnumerable'); if(ifs) et = ifs.a[0] || 'object'; } } }
    if(!et && (r.t === 'object' || this.isTV(r.t) || r.t === 'dynamic')) et = 'object';
    if(!et) this.err(`CS1579: foreach statement cannot operate on variables of type '${r.t}' because it does not contain a public instance or extension definition for 'GetEnumerator'`, n);
    if(isArr(r.t) && arrRank(r.t) > 1) et = elemOf(r.t);
    let src;
    if(isArr(r.t) && arrRank(r.t) === 1 || gp(r.t).n === 'List') src = r.c; else if(isArr(r.t)) src = `$flat(${r.c})`; else src = `$it(${r.c})`;
    let head, pre = '';
    const lt = n.t && n.t !== 'var' ? this.normT(n.t) : null;
    if(n.names){ const v = this.tmp(); head = `const ${v}`; pre = this.deconDecl(n.names, {c: v, t: et}); }
    else {
      const vt = lt || et; const js = this.declare(n.name, vt);
      if(lt && lt !== et && isNumT(lt) && isNumT(unn(et))) { const v = this.uid('$v'); head = `const ${v}`; pre = `let ${js} = ${this.numCv(v, et, lt)};\n`; }
      else head = `const ${js}`;
    }
    this.brk.push(null); const b = this.body(n.body); this.brk.pop(); this.popScope();
    return `for (${head} of ${src}) {\n${pre}${b}}\n`;
  },
  tryStmt(n){
    let s = `try ${this.block(n.b)}`;
    if(n.catches.length){
      const ev = this.uid('$e'); const saved = this.fn.catchVar; this.fn.catchVar = ev;
      let body = ''; let first = true, caught = false;
      for(const c of n.catches){
        this.pushScope(); const t = c.t ? this.normT(c.t) : 'Exception'; let cond;
        if(!c.t || t === 'Exception' || t === 'object') cond = 'true'; else { if(!this.isExc(t)) this.err(`CS0155: The type caught or thrown must be derived from System.Exception`, n); const inf = this.info(t); cond = `${ev} instanceof ${inf ? inf.js : gp(t).n}`; }
        let bind = ''; if(c.n){ const js = this.declare(c.n, t, null, true); bind = `((${js} = ${ev}), true)`; }
        if(c.w) cond = `${cond} && ${bind || 'true'} && (${this.cond(c.w)})`; else if(bind) cond = `${cond} && ${bind}`;
        const b = this.block(c.b); this.popScope();
        body += `${first ? '' : 'else '}if (${cond}) ${b}`; first = false;
        if(cond === 'true') { caught = true; break; }
      }
      this.fn.catchVar = saved;
      s += ` catch (${ev}) {\n${ev} = $exw(${ev});\n${body}${caught ? '' : `else throw ${ev};\n`}}\n`;
    }
    if(n.fin) s += ` finally ${this.block(n.fin)}`;
    return s + '\n';
  },
  switchStmt(n){
    const r = this.ex(n.e); const dt = r.t; const lab = this.uid('$sw');
    // simple constant switch?
    const simple = n.cases.every(c => c.labels.every(l => l.def || (!l.w && (l.p.k === 'pconst' && this.isConstExpr(l.p.e)))));
    this.pushScope();
    let out;
    if(simple){
      let body = '';
      for(const c of n.cases){
        for(const l of c.labels){ if(l.def) body += 'default:\n'; else { const cr = this.ex(l.p.e, dt); body += `case ${this.cv(cr, dt === 'char' ? 'char' : (this.isEnumT(dt) ? dt : dt), l.p.e)}:\n`; } }
        this.brk.push(null); body += '{\n' + this.blockInner(c.body) + '}\n'; this.brk.pop();
        const last = c.body[c.body.length - 1];
        if(!c.body.length || !last || !['break', 'return', 'throw', 'continue', 'yieldbreak'].includes(last.k) && !(last.k === 'block')) { if(c.body.length || true){ if(last && !this.endsJump(last)) this.err(`CS8070: Control cannot fall out of switch from final case label ('case ...')`, n); } }
      }
      out = `switch (${r.c}) {\n${body}}\n`;
    } else {
      const v = this.tmp(); let chain = '', defBody = null; let any = false;
      this.brk.push(lab);
      for(const c of n.cases){
        this.pushScope();
        const conds = []; let isDef = false;
        for(const l of c.labels){ if(l.def){ isDef = true; continue; } let cc = this.pat(l.p, v, dt); if(l.w) cc = `(${cc}) && (${this.cond(l.w)})`; conds.push(cc); }
        const b = '{\n' + this.blockInner(c.body) + '}\n'; this.popScope();
        if(isDef && !conds.length){ defBody = b; continue; }
        chain += `${any ? 'else ' : ''}if (${conds.join(' || ')}${isDef ? ' || true' : ''}) ${b}`; any = true;
      }
      if(defBody) chain += any ? `else ${defBody}` : defBody;
      this.brk.pop();
      out = `${lab}: {\n${v} = ${r.c};\n${chain}}\n`;
    }
    this.popScope(); return out;
  },
  endsJump(s){ if(['break', 'return', 'throw', 'continue', 'yieldbreak'].includes(s.k)) return true; if(s.k === 'block') return s.b.length && this.endsJump(s.b[s.b.length - 1]); if(s.k === 'if') return s.b && this.endsJump(s.a) && this.endsJump(s.b); if(s.k === 'while' && s.c.k === 'lit' && s.c.v === true) return true; if(s.k === 'try') return this.endsJump(s.b) && s.catches.every(c => this.endsJump(c.b)); return false; },
  isConstExpr(e){
    switch(e.k){ case 'lit': return e.nt !== 'null' || true; case 'paren': return this.isConstExpr(e.x); case 'un': return this.isConstExpr(e.x); case 'bin': return this.isConstExpr(e.l) && this.isConstExpr(e.r);
      case 'mem': { if(e.o.k === 'id'){ const i = this.types.get(e.o.n); if(i && !this.lookup(e.o.n)) return true; } return false; }
      case 'id': { if(this.lookup(e.n)) return false; const f = this.findField(this.cls && this.cls.name, e.n); return !!(f && f.kind === 'field' && f.f.isConst); }
    } return false;
  }
});
const IMPL = {sbyte: ['short', 'int', 'long', 'float', 'double', 'decimal'], byte: ['short', 'ushort', 'int', 'uint', 'long', 'ulong', 'float', 'double', 'decimal'], short: ['int', 'long', 'float', 'double', 'decimal'], ushort: ['int', 'uint', 'long', 'ulong', 'float', 'double', 'decimal'], int: ['long', 'float', 'double', 'decimal'], uint: ['long', 'ulong', 'float', 'double', 'decimal'], long: ['float', 'double', 'decimal'], ulong: ['float', 'double', 'decimal'], float: ['double'], char: ['ushort', 'int', 'uint', 'long', 'ulong', 'float', 'double', 'decimal'], decimal: [], double: []};
for(const k of Object.keys(IMPL)) if(k !== 'float' && k !== 'double' && k !== 'decimal') IMPL[k].push('BigInteger');
const RANGE = {sbyte: [-128, 127], byte: [0, 255], short: [-32768, 32767], ushort: [0, 65535], int: [-2147483648, 2147483647], uint: [0, 4294967295]};
const BITS = {sbyte: [8, 1], byte: [8, 0], short: [16, 1], ushort: [16, 0], int: [32, 1], uint: [32, 0], long: [64, 1], ulong: [64, 0]};
const wrapInt = (c, t) => t === 'int' ? `(${c})|0` : t === 'uint' ? `(${c})>>>0` : t === 'short' ? `(${c})<<16>>16` : t === 'ushort' ? `(${c})&65535` : t === 'byte' ? `(${c})&255` : t === 'sbyte' ? `(${c})<<24>>24` : c;
const wrapBig = (c, t) => t === 'long' ? `BigInt.asIntN(64, ${c})` : t === 'ulong' ? `BigInt.asUintN(64, ${c})` : c;
const lq = s => JSON.stringify(s);
Object.assign(Gen.prototype, {
  selfT(c){ return c.tps.length ? `${c.name}<${c.tps.join(',')}>` : c.name; },
  // ---- conversions ----
  numCv(c, f, t){
    f = this.under(unn(f)); t = this.under(unn(t)); if(f === t) return c;
    if(f === 'char'){ c = `${c}.charCodeAt(0)`; f = 'ushort'; if(t === 'int' || t === 'uint' || t === 'ushort') return c; }
    if(t === 'char'){ if(BIGS.has(f)) c = `Number(${c})`; return `String.fromCharCode(${c})`; }
    const fb = BIGS.has(f), tb = BIGS.has(t), ff = FLTS.has(f), tf = FLTS.has(t);
    if(fb && tb) return t === 'BigInteger' ? c : wrapBig(c, t);
    if(fb){ if(tf) return t === 'float' ? `Math.fround(Number(${c}))` : `Number(${c})`; const [b, s] = BITS[t]; return `Number(BigInt.as${s ? 'Int' : 'Uint'}N(${b}, ${c}))`; }
    if(tb){ if(ff) return t === 'long' ? `$d2l(${c})` : t === 'ulong' ? `$d2ul(${c})` : `BigInt(Math.trunc(${c}))`; return t === 'ulong' && (f === 'int' || f === 'short' || f === 'sbyte') ? `BigInt.asUintN(64, BigInt(${c}))` : `BigInt(${c})`; }
    if(ff){ if(tf) return t === 'float' ? `Math.fround(${c})` : c; if(t === 'int') return `$d2i(${c})`; if(t === 'uint') return `$d2ui(${c})`; return wrapInt(`$d2i(${c})`, t); }
    if(tf) return t === 'float' ? `Math.fround(${c})` : c;
    const rf = RANGE[f], rt = RANGE[t]; if(rf && rt && rf[0] >= rt[0] && rf[1] <= rt[1]) return c;
    return wrapInt(c, t);
  },
  convCost(from, to, r){
    if(from === to) return 0; if(!from || !to) return 5;
    if(to === 'object' || to === 'dynamic') return 20; if(from === 'dynamic') return 5;
    if(from === 'null') return this.isRefT(to) || isNullable(to) || this.isTV(to) ? 1 : Infinity;
    if(from === 'void') return Infinity;
    if(this.isTV(to) || this.isTV(from)) return 10;
    if(isNullable(to)){ if(isNullable(from)) return this.convCost(unn(from), unn(to), r) + 1; const c = this.convCost(from, unn(to), r); return c + 1; }
    if(isNullable(from)) return Infinity;
    const fe = this.isEnumT(from), te = this.isEnumT(to);
    if(fe || te){ if(te && !fe && r && r.lit && r.v === 0) return 4; return Infinity; }
    const fn_ = isNumT(from) || from === 'char', tn_ = isNumT(to) || to === 'char';
    if(fn_ && tn_){
      if(IMPL[from] && IMPL[from].includes(to)){ return 1 + Math.abs(['sbyte', 'byte', 'short', 'ushort', 'char', 'int', 'uint', 'long', 'ulong', 'float', 'double', 'decimal', 'BigInteger'].indexOf(to) - ['sbyte', 'byte', 'short', 'ushort', 'char', 'int', 'uint', 'long', 'ulong', 'float', 'double', 'decimal', 'BigInteger'].indexOf(from)); }
      if(r && r.lit && from === 'int' && RANGE[to] && r.v >= RANGE[to][0] && r.v <= RANGE[to][1]) return 4;
      if(r && r.lit && from === 'int' && (to === 'ulong') && r.v >= 0) return 4;
      if(r && r.lit && from === 'long' && to === 'ulong' && r.v >= 0) return 4;
      return Infinity;
    }
    if(fn_ || tn_ || from === 'bool' || to === 'bool' || from === 'string' || to === 'string'){
      if(to === 'string' || from === 'string' || from === 'bool' || to === 'bool' || fn_ || tn_) { const fo = this.info(from); if(fo && this.userConv(from, to, true)) return 5; const to_ = this.info(to); if(to_ && this.userConv(from, to, true)) return 5; return Infinity; }
    }
    if(isFn(to)){ if(isFn(from)) return fnParts(from).ps.length === fnParts(to).ps.length ? 0 : Infinity; if(from === '$mg') return 1; return Infinity; }
    if(isFn(from)) return Infinity;
    if(isArr(to)){ if(!isArr(from)) return Infinity; if(arrRank(to) !== arrRank(from)) return Infinity; const e = this.convCost(elemOf(from), elemOf(to)); return e === 0 ? 0 : (this.isRefT(elemOf(from)) && e < Infinity ? 2 : Infinity); }
    if(isArr(from)){ const g = gp(to); if(g.n === 'IEnumerable' || g.n === 'List' && false) return 2; if(g.n === 'Array') return 2; return Infinity; }
    if(isTup(to)){ if(!isTup(from)) return Infinity; const a = tupEls(from), b = tupEls(to); if(a.length !== b.length) return Infinity; let s = 0; for(let i = 0; i < a.length; i++){ const c = this.convCost(a[i].t, b[i].t); if(c === Infinity) return c; s += c; } return s; }
    if(isTup(from)) return Infinity;
    const gf = gp(from), gt = gp(to); const fi = this.types.get(gf.n), ti = this.types.get(gt.n);
    if(fi || ti){
      if(fi && ti){ if(this.isSub(from, to)) return 1; if(this.userConv(from, to, true)) return 5; return Infinity; }
      if(fi){ if(this.isSub(from, to)) return 1; if(gt.n === 'IEnumerable' && this.findMethods(from, 'GetEnumerator').length) return 3; if(this.userConv(from, to, true)) return 5; if(this.isExc(from) && LIB[gt.n]) return this.isSub(from, to) ? 1 : Infinity; return LIB[gt.n] || gt.n === 'IComparable' || gt.n === 'IDisposable' || gt.n === 'IEquatable' || gt.n === 'IEnumerable' || gt.n === 'IEnumerator' ? 3 : Infinity; }
      if(ti){ if(this.userConv(from, to, true)) return 5; return this.isExc(to) && this.isExc(from) && this.isSub(from, to) ? 1 : Infinity; }
    }
    if(gf.n === gt.n && gf.a.length === gt.a.length) { let s = 0; for(let i = 0; i < gf.a.length; i++){ const c = this.convCost(gf.a[i], gt.a[i]); if(c === Infinity) return c; s += c; } return s ? s + 1 : 0; }
    if(this.isExc(from) && this.isExc(to)) return this.isSub(from, to) ? 1 : Infinity;
    const el = elemOfIter(from);
    if(el && (gt.n === 'IEnumerable' || gt.n === 'ICollection')){ const c = this.convCost(el, gt.a[0] || 'object'); return c === Infinity ? c : 2 + c; }
    if(gt.n === 'IComparable' || gt.n === 'IEquatable' || gt.n === 'IDisposable' || gt.n === 'IFormattable') return 3;
    if(LIB[gf.n] && LIB[gt.n] || el) return Infinity;
    return 5;
  },
  userConv(from, to, implicitOnly){
    for(const t of [from, to]){ const i = this.info(t); if(!i) continue; for(const o of i.ops){ if(o.op !== '$conv') continue; if(implicitOnly && o.conv !== 'implicit') continue; if(unn(o.ret) === unn(to) && unn(o.params[0].t) === unn(from) || (o.params[0].t === from && o.ret === to)) return o; } }
    return null;
  },
  copyS(r, t){ return (this.isStructT(t) && (r.lv || r.shared)) ? `${r.c}.$cl()` : r.c; },
  cv(r, to, n){
    if(!to || to === 'var') return r.c;
    const from = r.t;
    if(from === to) return this.copyS(r, to);
    if(r.mg){ return this.mgCode(r, to, n); }
    if(r.t === '$type') this.err(`CS0119: '${r.tname}' is a type, which is not valid in the given context`, n);
    const cost = this.convCost(from, to, r);
    if(cost === Infinity){
      const fu = unn(from), tu = unn(to);
      if(isNullable(from) && !isNullable(to) && (isNumT(tu) || tu === 'bool' || tu === 'char') && fu === tu) this.err(`CS0266: Cannot implicitly convert type '${from}' to '${to}'. An explicit conversion exists (are you missing a cast?)`, n);
      if((isNumT(this.under(fu)) || fu === 'char') && (isNumT(this.under(tu)) || tu === 'char') && !this.isEnumT(fu) && !this.isEnumT(tu)) this.err(`CS0266: Cannot implicitly convert type '${from}' to '${to}'. An explicit conversion exists (are you missing a cast?)`, n);
      if(from === 'null') this.err(`CS0037: Cannot convert null to '${to}' because it is a non-nullable value type`, n);
      this.err(`CS0029: Cannot implicitly convert type '${from}' to '${to}'`, n);
    }
    return this.convCode(r, to);
  },
  convCode(r, to){
    const from = r.t, fu = unn(from), tu = unn(to);
    if(from === 'null' || to === 'object' || to === 'dynamic' || this.isTV(to) || this.isTV(from) || from === 'dynamic') return this.copyS(r, to === 'object' ? from : to);
    if(isNullable(to) && !isNullable(from)) return this.convCode(r, tu);
    if(isNullable(to) && isNullable(from)){ if(fu === tu) return r.c; return `$nn(${r.c}, v => ${this.convCode({c: 'v', t: fu}, tu)})`; }
    if((isNumT(this.under(fu)) || fu === 'char') && (isNumT(this.under(tu)) || tu === 'char')) return this.numCv(r.c, fu, tu);
    const uc = this.userConv(from, to, true); if(uc) return `${uc.cls.js}.$opConv${uc.idx}(${r.c})`;
    if(isFn(to) && isFn(from)) return r.c;
    return this.copyS(r, to);
  },
  explicitCv(r, to, n){
    const from = r.t; const fu = unn(from), tu = unn(to);
    if(from === to) return r.c;
    const uc = this.userConv(from, to, false); if(uc) return `${uc.cls.js}.$opConv${uc.idx}(${r.c})`;
    const fe = this.isEnumT(fu), te = this.isEnumT(tu);
    const fnum = isNumT(this.under(fu)) || fu === 'char', tnum = isNumT(this.under(tu)) || tu === 'char';
    if(fnum && tnum){ let c = this.numCv(r.c, this.under(fu), this.under(tu)); return c; }
    if(fu === 'string' && tnum && false) {}
    if(tu === 'object' || to === 'dynamic' || this.isTV(to) || this.isTV(from) || from === 'object' && (isNumT(tu) || tu === 'bool' || tu === 'char' || tu === 'string')){
      if(from === 'object' || from === 'dynamic'){ if(isNumT(tu) || tu === 'bool' || tu === 'char' || tu === 'string') return `$unbox(${r.c}, ${lq(tu)})`; const i = this.info(tu); if(i && i.kind !== 'enum') return i.kind === 'interface' ? `$castI(${r.c}, ${lq(tu)})` : `$cast(${r.c}, ${i.js})`; if(this.isExc(tu)) return `$cast(${r.c}, ${gp(tu).n})`; }
      return r.c;
    }
    if(this.convCost(from, to, r) < Infinity) return this.convCode(r, to);
    const ti = this.info(tu), fi = this.info(fu);
    if(ti && (this.isSub(tu, fu) || fi && this.isSub(fu, tu) || fu === 'object')) return ti.kind === 'interface' ? `$castI(${r.c}, ${lq(tu)})` : `$cast(${r.c}, ${ti.js})`;
    if(this.isExc(tu) && this.isExc(fu)) return `$cast(${r.c}, ${gp(tu).n})`;
    if(fi && fi.kind === 'interface' || ti && ti.kind === 'interface') return r.c;
    if(isArr(tu) && isArr(fu) || gp(tu).n === gp(fu).n || (LIB[gp(tu).n] && LIB[gp(fu).n])) return r.c;
    this.err(`CS0030: Cannot convert type '${from}' to '${to}'`, n);
  },
  toStr(r){
    const t = r.t, c = r.c;
    if(t === 'string') return r.lit ? c : `$ss(${c})`;
    if(t === 'char') return c;
    if(isNullable(t)) return `$str(${c})`;
    if(INTS.has(t)) return `String(${c})`;
    if(BIGS.has(t)) return `String(${c})`;
    if(t === 'float' || t === 'double' || t === 'decimal') return `$dstr(${c})`;
    if(t === 'bool') return `(${c} ? "True" : "False")`;
    if(this.isEnumT(t)) return `${this.info(t).js}.$n(${c})`;
    if(t === 'null') return '""';
    return `$str(${c})`;
  },
  // ---- main dispatcher ----
  ex(n, hint, discard){
    this.line = n.line || this.line;
    switch(n.k){
      case 'lit': return this.lit(n);
      case 'paren': { const r = this.ex(n.x, hint); return Object.assign({}, r, {c: `(${r.c})`, lit: false, lv: false}); }
      case 'id': return this.idEx(n, hint);
      case 'this': { if(this.isStatic || !this.cls) this.err("CS0026: Keyword 'this' is not valid in a static property, static method, or static field initializer", n); return {c: 'this', t: this.selfT(this.cls), lv: this.cls.kind !== 'struct' ? false : true, thisRef: true}; }
      case 'base': return {c: 'super', t: this.cls.baseT || 'object', base: true};
      case 'mem': return this.memEx(n, hint);
      case 'idx': return this.idxEx(n);
      case 'call': return this.callEx(n, hint);
      case 'new': return this.newEx(n, hint);
      case 'newarr': return this.newArr(n);
      case 'arrlit': return this.arrLit(n, hint);
      case 'tuple': return this.tupleEx(n, hint);
      case 'anon': return this.anonEx(n);
      case 'lambda': return this.lamEx(n, hint);
      case 'un': return this.unEx(n, hint);
      case 'post': return this.postEx(n);
      case 'bin': return this.binEx(n, hint);
      case 'asg': return this.asgEx(n, discard);
      case 'cond': return this.condEx(n, hint);
      case 'cast': return this.castEx(n);
      case 'is': return this.isEx(n);
      case 'as': { const r = this.ex(n.x); const t = this.normT(n.t); const v = this.simple(r.c) ? r.c : this.tmp(); const pre = v === r.c ? '' : `${v} = ${r.c}, `; return {c: `(${pre}${this.typeTest(v, t, r.t)} ? ${v} : null)`, t: this.isRefT(t) ? t : t + '?'}; }
      case 'sw': return this.swEx(n, hint);
      case 'istr': return this.istrEx(n);
      case 'def': { const t = n.t ? this.normT(n.t) : hint; if(!t) this.err("CS8716: There is no target type for the default literal", n); return {c: this.defv(t), t}; }
      case 'typeof': { const t = this.normT(n.t); return {c: `$typeof(${lq(t)}, ${this.info(t) ? this.info(t).js : 'null'})`, t: 'Type'}; }
      case 'sizeof': { const m = {int: 4, long: 8, byte: 1, sbyte: 1, short: 2, ushort: 2, uint: 4, ulong: 8, float: 4, double: 8, char: 2, bool: 1, decimal: 16}; return {c: String(m[n.t] || 4), t: 'int'}; }
      case 'await': return this.ex(n.x, hint);
      case 'with': { const r = this.ex(n.x); const tmp = this.tmp(); const items = this.initItems(tmp, r.t, n.init); return {c: `(${tmp} = ${r.c}.$cl(), ${items}${tmp})`, t: r.t}; }
      case 'hat': case 'range': this.err('CS0518: Index and range expressions are only supported in indexers', n);
    }
    this.err(`Unsupported expression '${n.k}'`, n);
  },
  simple(c){ return /^[A-Za-z_$][\w$]*(\.[A-Za-z_$][\w$]*)*$/.test(c) || /^-?\d+n?$/.test(c); },
  lit(n){
    const t = n.nt; let v = n.v;
    switch(t){
      case 'int': case 'uint': return {c: v < 0 ? `(${v})` : String(v), t, lit: true, v: Number(v)};
      case 'long': case 'ulong': { if(t === 'long' && n.neg && v === -2147483648n) return {c: '(-2147483648)', t: 'int', lit: true, v: -2147483648}; return {c: v < 0 ? `(${v}n)` : `${v}n`, t, lit: true, v: Number(v)}; }
      case 'double': case 'float': case 'decimal': { let s = String(v); if(t === 'float') s = String(Math.fround(v)); return {c: v < 0 || Object.is(v, -0) ? `(${s})` : s, t, lit: true, v}; }
      case 'string': return {c: lq(v), t: 'string', lit: true, v};
      case 'char': return {c: lq(v), t: 'char', lit: true, v};
      case 'bool': return {c: String(v), t: 'bool', lit: true, v};
      case 'null': return {c: 'null', t: 'null', lit: true};
    }
  },
  // ---- identifiers & members ----
  fnTypeOfMethod(m, map){ return mkFn(m.params.map(p => subst(p.t, map)), subst(m.ret, map)); },
  idEx(n, hint){
    const name = n.n; const v = this.lookup(name);
    if(v){
      if(v.fn){ const lf = v.lf; return {c: v.js, t: mkFn(lf.params.map(p => p.t), lf.ret), localFn: v, lv: false}; }
      return {c: v.ref ? v.js + '.v' : v.js, t: v.t, lv: true, local: v};
    }
    for(let c = this.cls; c; c = c.outer){
      const st = this.selfT(c); const f = this.findField(st, name);
      if(f){
        const stat = f.f.static;
        if(!stat && (this.isStatic || c !== this.cls && !this.bases(this.cls, new Map()).some(b => b.info === c))) this.err(`CS0120: An object reference is required for the non-static field, method, or property '${f.f.cls.name}.${name}'`, n);
        if(f.f.cv !== undefined && f.f.isConst){ const lr = typeof f.f.cv === 'string' ? {c: lq(f.f.cv), t: 'string'} : {c: String(f.f.cv), t: f.t}; if(typeof f.f.cv === 'number'){ return this.cv({c: String(f.f.cv), t: 'int', lit: true, v: f.f.cv}, f.t) === '' ? lr : {c: BIGS.has(f.t) ? f.f.cv + 'n' : (f.f.cv < 0 ? `(${f.f.cv})` : String(f.f.cv)), t: f.t, lit: true, v: f.f.cv}; } }
        return {c: stat ? `${f.f.cls.js}.${name}` : `this.${name}`, t: f.t, lv: true, member: f, isStaticM: stat};
      }
      const ms = this.findMethods(st, name);
      if(ms.length) return {mg: ms, c: '', t: '$mg', mgName: name, recvStatic: ms.every(x => x.m.static), selfRecv: c === this.cls ? 'this' : null, inCls: c};
    }
    if(this.ext.has(name) && false) {}
    const head = this.headOf(n);
    if(head) return {c: '', t: '$type', tname: head.t, head};
    if(this.cls && !this.isStatic && LIB.object.m[name] !== undefined) return {mg: [], c: 'this', t: '$mg', mgName: name, libRecv: {c: 'this', t: this.cls.name}};
    this.err(`CS0103: The name '${name}' does not exist in the current context`, n);
  },
  headOf(n){ // type name or namespace
    if(n.k === 'id'){
      if(this.lookup(n.n)) return null;
      const nm = n.n; const targs = n.targs ? '<' + n.targs.map(t => this.normT(t)).join(',') + '>' : '';
      if(this.types.has(nm)) return {kind: 'type', t: nm + targs, info: this.types.get(nm)};
      if(this.alias.has(nm)) return {kind: 'type', t: this.normT(nm)};
      if(PRIM.has(nm) || STATIC_TYPES.has(nm) || LIB[nm] || EXC.hasOwnProperty(nm) || ALIAS[nm] || ['List', 'Dictionary', 'HashSet', 'Queue', 'Stack', 'SortedDictionary', 'SortedSet', 'StringBuilder', 'KeyValuePair', 'Lazy', 'Tuple', 'ValueTuple', 'Func', 'Action', 'IEnumerable', 'Nullable'].includes(nm)) return {kind: 'type', t: ALIAS[nm] || nm + targs};
      if(NAMESPACES.has(nm)) return {kind: 'ns'};
      return null;
    }
    if(n.k === 'mem'){
      const h = this.headOf(n.o); if(!h) return null;
      if(h.kind === 'ns'){ return this.headOf({k: 'id', n: n.n, targs: n.targs, line: n.line}) || (NAMESPACES.has(n.n) ? {kind: 'ns'} : null); }
      if(h.kind === 'type' && h.info){ const nested = this.types.get(n.n); if(nested && nested.outer === h.info) return {kind: 'type', t: n.n, info: nested}; }
      return null;
    }
    return null;
  },
  memEx(n, hint){
    const o = n.o;
    if(!n.nc){
      const h = (o.k === 'id' || o.k === 'mem') ? this.headOf(o) : null;
      if(h && h.kind === 'ns') { const h2 = this.headOf(n); if(h2) return h2.kind === 'ns' ? {c: '', t: '$ns'} : {c: '', t: '$type', tname: h2.t, head: h2}; this.err(`CS0234: The type or namespace name '${n.n}' does not exist in the namespace`, n); }
      if(h && h.kind === 'type') return this.staticMem(h, n);
    }
    let r = this.ex(o);
    if(r.t === '$type'){ return this.staticMem(r.head || {kind: 'type', t: r.tname, info: this.types.get(gp(r.tname).n)}, n); }
    if(r.t === '$ns'){ const h = this.headOf({k: 'id', n: n.n, line: n.line}); if(h) return {c: '', t: '$type', tname: h.t, head: h}; return {c: '', t: '$ns'}; }
    return this.instMem(r, n.n, n);
  },
  staticMem(h, n){
    const name = n.n, t = h.t, info = h.info || this.info(t);
    if(info){
      if(info.kind === 'enum'){ const v = info.items.get(name); if(v !== undefined) return {c: v < 0 ? `(${v})` : String(v), t: info.name, lit: true, v, enumItem: true}; if(this.types.get(name)) {} this.err(`CS0117: '${info.name}' does not contain a definition for '${name}'`, n); }
      const f = this.findField(t, name);
      if(f){
        if(!f.f.static) this.err(`CS0120: An object reference is required for the non-static field, method, or property '${info.name}.${name}'`, n);
        if(f.f.cv !== undefined && f.f.isConst && typeof f.f.cv === 'number') return {c: BIGS.has(f.t) ? f.f.cv + 'n' : (f.f.cv < 0 ? `(${f.f.cv})` : String(f.f.cv)), t: f.t, lit: true, v: f.f.cv};
        return {c: `${f.f.cls.js}.${name}`, t: f.t, lv: true, member: f, isStaticM: true};
      }
      const ms = this.findMethods(t, name); if(ms.length) return {mg: ms, c: '', t: '$mg', mgName: name, recvStatic: true, staticCls: info};
      const nested = this.types.get(name); if(nested && nested.outer === info) return {c: '', t: '$type', tname: name, head: {kind: 'type', t: name, info: nested}};
      this.err(`CS0117: '${info.name}' does not contain a definition for '${name}'`, n);
    }
    const g = gp(t); const key = g.n;
    const sp = STATP[key] && STATP[key][name];
    if(sp) return {c: sp[1], t: typeof sp[0] === 'function' ? sp[0](this, g) : sp[0]};
    if(LIB[key] || STATIC_TYPES.has(key)) return {mg: [], c: '', t: '$mg', mgName: name, builtinStatic: key};
    this.err(`CS0117: '${t}' does not contain a definition for '${name}'`, n);
  },
  instMem(r, name, n){
    let t = r.t; const nc = n.nc; const oc = r.c;
    const nul = (c, mt) => nc ? {c: `${oc}?.${c}`, t: this.isRefT(mt) || isNullable(mt) ? mt : mt + '?'} : {c: `${oc}.${c}`, t: mt};
    if(r.mg) this.err(`CS0119: '${r.mgName}' is a method group, not valid in this context`, n);
    let ut = unn(t);
    if(isNullable(t)){ if(name === 'HasValue') return {c: `(${oc} != null)`, t: 'bool'}; if(name === 'Value') return {c: `$nv(${oc})`, t: ut}; }
    if(t === 'null') this.err(`CS0023: Operator '.' cannot be applied to operand of type '<null>'`, n);
    if(isTup(ut)){ const els = tupEls(ut); let i = els.findIndex(e => e.n === name); if(i < 0){ const m = /^Item(\d+)$/.exec(name); if(m) i = +m[1] - 1; } if(i >= 0 && els[i]) return {c: `${oc}${nc ? '?.' : ''}[${i}]`, t: els[i].t, lv: true, tupIdx: i}; this.err(`CS1061: '${ut}' does not contain a definition for '${name}'`, n); }
    if(isArr(ut)){ if(name === 'Length') return {c: arrRank(ut) > 1 ? `$len(${oc})` : `${oc}${nc ? '?.' : '.'}length`, t: nc ? 'int?' : 'int'}; if(name === 'Rank') return {c: String(arrRank(ut)), t: 'int'}; if(name === 'LongLength') return {c: `BigInt(${oc}.length)`, t: 'long'}; if(LIB.Array.m[name] !== undefined || LIB.List.m[name] !== undefined || this.linqHas(name) || this.ext.has(name) || LIB.object.m[name] !== undefined) return {mg: [], c: oc, t: '$mg', mgName: name, libRecv: r, nc}; this.err(`CS1061: '${t}' does not contain a definition for '${name}'`, n); }
    if(ut === 'string'){ if(name === 'Length') return {c: `${oc}${nc ? '?.' : '.'}length`, t: nc ? 'int?' : 'int'}; if(LIB.string.m[name] !== undefined || this.linqHas(name) || this.ext.has(name)) return {mg: [], c: oc, t: '$mg', mgName: name, libRecv: r, nc}; this.err(`CS1061: 'string' does not contain a definition for '${name}'`, n); }
    if(ut.startsWith('$anon')){ const a = this.anon.get(ut); const f = a.get(name); if(!f) this.err(`CS1061: '<anonymous type>' does not contain a definition for '${name}'`, n); return {c: `${oc}.${name}`, t: f}; }
    const f = this.findField(ut, name);
    if(f){
      if(f.f.static) this.err(`CS0176: Member '${f.f.cls.name}.${name}' cannot be accessed with an instance reference; qualify it with a type name instead`, n);
      const res = nul(name, f.t); res.lv = true; res.member = f; res.recvThis = r.thisRef; res.recv = r; return res;
    }
    const ms = this.findMethods(ut, name); if(ms.length) return {mg: ms, c: oc, t: '$mg', mgName: name, recvCode: oc, nc};
    const g = gp(ut); const info = this.info(ut);
    if(isFn(ut) && name === 'Invoke') return {mg: [], c: oc, t: '$mg', mgName: 'Invoke', fnRecv: r};
    const lib = LIB[g.n];
    if(lib){
      const tpm = new Map((lib.tp || []).map((x, i) => [x, g.a[i] || 'object']));
      if(lib.p[name] !== undefined){
        const rt = subst(lib.p[name], tpm);
        if(name === 'Count' && (g.n === 'List')) return nul('length', rt);
        if(g.n === 'Dictionary' && name === 'Count') return nul('Count', rt);
        return nul(name, rt);
      }
      if(lib.m[name] !== undefined || this.linqHas(name)) return {mg: [], c: oc, t: '$mg', mgName: name, libRecv: r, nc};
      if(elemOfIter(ut) && name === 'Count') return nul('length', 'int');
    }
    if(elemOfIter(ut) && (this.linqHas(name))) return {mg: [], c: oc, t: '$mg', mgName: name, libRecv: r, nc};
    if(this.isExc(ut) && LIB.Exception.p[name] !== undefined) return nul(name, LIB.Exception.p[name]);
    if((this.isTV(ut) || ut === 'dynamic') && (LIB.object.m[name] !== undefined || name === 'CompareTo')) return {mg: [], c: oc, t: '$mg', mgName: name, libRecv: r, nc};
    if(this.isTV(ut) || ut === 'dynamic' || ut === 'object' && false) return nul(name, 'dynamic');
    if(info && info.kind === 'enum') { /* enum instance members */ return {mg: [], c: oc, t: '$mg', mgName: name, libRecv: r, nc}; }
    if(this.ext.has(name)) return {mg: [], c: oc, t: '$mg', mgName: name, libRecv: r, nc};
    if((isNumT(this.under(ut)) || ut === 'char' || ut === 'bool' || (info && info.kind === 'enum')) && (LIB.object.m[name] !== undefined || ['CompareTo', 'HasFlag', 'ToUpper', 'ToLower', 'IsNaN'].includes(name))) return {mg: [], c: oc, t: '$mg', mgName: name, libRecv: r, nc};
    if(name === 'Result') return {c: oc, t: ut};
    if(name === 'IsCompleted') return {c: 'true', t: 'bool'};
    if(name === 'Wait' || name === 'GetAwaiter' || name === 'GetResult') return {mg: [], c: oc, t: '$mg', mgName: name, libRecv: r, nc};
    if(ut === 'object' || LIB.object.m[name]) return {mg: [], c: oc, t: '$mg', mgName: name, libRecv: r, nc};
    this.err(`CS1061: '${t}' does not contain a definition for '${name}' and no accessible extension method '${name}' accepting a first argument of type '${t}' could be found`, n);
  },
  linqHas(name){ return Object.prototype.hasOwnProperty.call(LINQ, name); },
  // ---- indexers ----
  idxEx(n){
    const o = this.ex(n.o); let t = unn(o.t); const nc = n.nc;
    const arg0 = n.args[0];
    const wrapNc = r => nc ? Object.assign(r, {c: `(${o.c} == null ? null : ${r.c})`, t: this.isRefT(r.t) ? r.t : r.t + '?'}) : r;
    const arg = a => { if(a.k === 'hat') return {hat: this.ex(a.x, 'int'), c: null}; return null; };
    // ranges / hats
    if(n.args.length === 1 && (arg0.k === 'range' || arg0.k === 'hat')){
      const oc = this.simple(o.c) ? o.c : this.tmp(); const pre = oc === o.c ? '' : `(${oc} = ${o.c}, `;
      if(arg0.k === 'hat'){ const x = this.cv(this.ex(arg0.x, 'int'), 'int'); const el = t === 'string' ? 'char' : isArr(t) ? elemOf(t) : (gp(t).n === 'List' ? gp(t).a[0] : null); if(!el) this.err(`CS0021: Cannot apply indexing with [] to an expression of type '${o.t}'`, n); const code = t === 'string' ? `$sat(${oc}, ${oc}.length - ${x})` : `$ai(${oc}, ${oc}.length - ${x})`; return wrapNc({c: pre ? `${pre}${code})` : code, t: el, lv: t !== 'string'}); }
      const ix = x => x ? (x.k === 'hat' ? `$hat(${this.cv(this.ex(x.x, 'int'), 'int')})` : this.cv(this.ex(x, 'int'), 'int')) : 'null';
      const code = `$rng(${oc}, ${ix(arg0.a)}, ${ix(arg0.b)})`;
      return wrapNc({c: pre ? `${pre}${code})` : code, t: t === 'string' ? 'string' : isArr(t) ? t : t});
    }
    if(isArr(t)){
      const rank = arrRank(t); if(n.args.length !== rank) this.err(`CS0022: Wrong number of indices inside []; expected ${rank}`, n);
      const idx = n.args.map(a => this.idxCode(a));
      const el = elemOf(t);
      if(rank === 1) return wrapNc({c: `$ai(${o.c}, ${idx[0]})`, t: el, lv: true, idxOf: {kind: 'arr', o, idx}});
      return wrapNc({c: `$ai(${idx.slice(0, -1).reduce((acc, i) => `$ai(${acc}, ${i})`, o.c)}, ${idx[idx.length - 1]})`, t: el, lv: true, idxOf: {kind: 'arr2', o, idx}});
    }
    if(t === 'string') return wrapNc({c: `$sat(${o.c}, ${this.idxCode(n.args[0])})`, t: 'char'});
    const g = gp(t);
    if(g.n === 'List' || g.n === 'Span'){ return wrapNc({c: `$li(${o.c}, ${this.idxCode(n.args[0])})`, t: g.a[0], lv: true, idxOf: {kind: 'list', o, idx: [this.idxCode(n.args[0])]}}); }
    if(g.n === 'Dictionary' || g.n === 'SortedDictionary' || g.n === 'SortedList'){ const k = this.cv(this.ex(n.args[0], g.a[0]), g.a[0], n); return wrapNc({c: `${o.c}.$get(${k})`, t: g.a[1], lv: true, idxOf: {kind: 'dict', o, idx: [k]}}); }
    if(g.n === 'StringBuilder') return wrapNc({c: `${o.c}.$at(${this.idxCode(n.args[0])})`, t: 'char'});
    if(g.n === 'LinkedList' || g.n === 'IEnumerable') this.err(`CS0021: Cannot apply indexing with [] to an expression of type '${o.t}'`, n);
    const info = this.info(t);
    if(info){
      const args = n.args.map(a => ({node: a, r: this.ex(a)}));
      for(const b of this.bases(info, this.tmap(t))) for(const ix of b.info.indexers){
        if(ix.params.length !== args.length) continue;
        if(!args.every((a, i) => this.convCost(a.r.t, subst(ix.params[i].t, b.map), a.r) < Infinity)) continue;
        const codes = args.map((a, i) => this.cv(a.r, subst(ix.params[i].t, b.map), a.node)).join(', ');
        return wrapNc({c: `${o.c}.$ig${ix.idx}(${codes})`, t: subst(ix.t, b.map), lv: !!ix.set, idxOf: {kind: 'user', o, ix, codes: args.map((a, i) => this.cv(a.r, subst(ix.params[i].t, b.map), a.node)), map: b.map}});
      }
    }
    if(this.isTV(t) || t === 'dynamic' || t === 'object') return wrapNc({c: `$dynidx(${o.c}, ${this.ex(n.args[0]).c})`, t: 'dynamic'});
    this.err(`CS0021: Cannot apply indexing with [] to an expression of type '${o.t}'`, n);
  },
  idxCode(a){ if(a.k === 'range' || a.k === 'hat') this.err('CS0021: Index expressions not supported here', a); const r = this.ex(a, 'int'); const u = this.under(unn(r.t)); if(BIGS.has(u)) return `Number(${r.c})`; if(u === 'char') return `${r.c}.charCodeAt(0)`; if(!INTS.has(u) && u !== 'dynamic' && u !== 'object' && !this.isTV(u)) this.err(`CS0029: Cannot implicitly convert type '${r.t}' to 'int'`, a); return r.c; },
  // ---- lvalues ----
  lvRef(n){
    switch(n.k){
      case 'paren': return this.lvRef(n.x);
      case 'id': {
        const r = this.idEx(n);
        if(r.local){ return {t: r.t, pre: '', get: r.c, set: x => `${r.c} = ${x}`}; }
        if(r.member){ const f = r.member.f; if(f.kind === undefined && false) {} if(r.member.kind === 'prop' && !f.set && !f.auto) this.err(`CS0200: Property or indexer '${f.cls.name}.${f.name}' cannot be assigned to -- it is read only`, n); if(r.member.kind === 'field' && (f.isConst)) this.err(`CS0131: The left-hand side of an assignment must be a variable, property or indexer`, n); return {t: r.t, pre: '', get: r.c, set: x => `${r.c} = ${x}`, member: r.member}; }
        this.err('CS0131: The left-hand side of an assignment must be a variable, property or indexer', n);
      }
      case 'mem': {
        const r = this.memEx(n);
        if(!r.lv) { if(r.t && r.c && r.member === undefined) this.err(`CS0131: The left-hand side of an assignment must be a variable, property or indexer`, n); }
        if(r.member){ const f = r.member.f; if(r.member.kind === 'prop' && !f.set && !f.auto) this.err(`CS0200: Property or indexer '${f.cls.name}.${f.name}' cannot be assigned to -- it is read only`, n); if(r.member.kind === 'prop' && f.set && f.set.init && !(this.fn && this.cls === f.cls) && false) {} if(r.member.kind === 'field' && f.ro && !(this.cls === f.cls)) this.err(`CS0191: A readonly field cannot be assigned to (except in a constructor or init-only setter of the type in which the field is defined)`, n); }
        if(r.tupIdx !== undefined){ const o = this.ex(n.o); const tv = this.simple(o.c) ? o.c : this.tmp(); const pre = tv === o.c ? '' : `${tv} = ${o.c}`; return {t: r.t, pre, get: `${tv}[${r.tupIdx}]`, set: x => `${tv}[${r.tupIdx}] = ${x}`}; }
        if(r.isStaticM) return {t: r.t, pre: '', get: r.c, set: x => `${r.c} = ${x}`, member: r.member};
        const o = this.ex(n.o); const tv = this.simple(o.c) ? o.c : this.tmp(); const pre = tv === o.c ? '' : `${tv} = ${o.c}`;
        return {t: r.t, pre, get: `${tv}.${n.n}`, set: x => `${tv}.${n.n} = ${x}`, member: r.member};
      }
      case 'idx': {
        const r = this.idxEx(n); const io = r.idxOf; if(!io) this.err('CS0131: The left-hand side of an assignment must be a variable, property or indexer', n);
        const pre = []; const tmpv = c => { if(this.simple(c)) return c; const t = this.tmp(); pre.push(`${t} = ${c}`); return t; };
        const oc = tmpv(io.o.c);
        if(io.kind === 'arr' || io.kind === 'list'){ const f = io.kind === 'arr' ? '$ai' : '$li', s = io.kind === 'arr' ? '$ast' : '$lst'; const ic = tmpv(io.idx[0]); return {t: r.t, pre: pre.join(', '), get: `${f}(${oc}, ${ic})`, set: x => `${s}(${oc}, ${ic}, ${x})`}; }
        if(io.kind === 'arr2'){ const outer = io.idx.slice(0, -1).reduce((acc, i) => `$ai(${acc}, ${i})`, oc); const rowv = tmpv(outer); const ic = tmpv(io.idx[io.idx.length - 1]); return {t: r.t, pre: pre.join(', '), get: `$ai(${rowv}, ${ic})`, set: x => `$ast(${rowv}, ${ic}, ${x})`}; }
        if(io.kind === 'dict'){ const kc = tmpv(io.idx[0]); return {t: r.t, pre: pre.join(', '), get: `${oc}.$get(${kc})`, set: x => `${oc}.$set(${kc}, ${x})`}; }
        if(io.kind === 'user'){ if(!io.ix.set) this.err(`CS0200: Property or indexer cannot be assigned to -- it is read only`, n); const codes = io.codes.map(tmpv); return {t: r.t, pre: pre.join(', '), get: `${oc}.$ig${io.ix.idx}(${codes.join(', ')})`, set: x => `${oc}.$is${io.ix.idx}(${codes.concat([x]).join(', ')})`}; }
        this.err('CS0131: The left-hand side of an assignment must be a variable, property or indexer', n);
      }
    }
    this.err('CS0131: The left-hand side of an assignment must be a variable, property or indexer', n);
  },
  pre(lv, code){ return lv.pre ? `(${lv.pre}, ${code})` : `(${code})`; },
  // ---- operators ----
  promote(a, b){
    a = this.under(a); b = this.under(b);
    if(a === 'char') a = 'int'; if(b === 'char') b = 'int';
    if(a === 'BigInteger' || b === 'BigInteger') return (FLTS.has(a) || FLTS.has(b)) ? 'double' : 'BigInteger';
    if(a === 'decimal' || b === 'decimal') return 'decimal';
    if(a === 'double' || b === 'double') return 'double';
    if(a === 'float' || b === 'float') return 'float';
    if(a === 'ulong' || b === 'ulong'){ return 'ulong'; }
    if(a === 'long' || b === 'long') return 'long';
    if(a === 'uint' || b === 'uint'){ if((a === 'uint' || b === 'uint') && (a === 'int' || b === 'int' || a === 'sbyte' || b === 'sbyte' || a === 'short' || b === 'short')) return 'long'; return 'uint'; }
    return 'int';
  },
  arith(op, l, r, n){
    const lt = this.under(unn(l.t)), rt = this.under(unn(r.t));
    const num = t => isNumT(t) || t === 'char';
    if(!num(lt) || !num(rt)) this.err(`CS0019: Operator '${op}' cannot be applied to operands of type '${l.t}' and '${r.t}'`, n);
    if(op === '<<' || op === '>>' || op === '>>>'){
      const P = this.promote(lt, 'int'); if(FLTS.has(P)) this.err(`CS0019: Operator '${op}' cannot be applied to operands of type '${l.t}' and '${r.t}'`, n);
      const a = this.numCv(l.c, lt, P); let b = this.numCv(r.c, rt, 'int');
      if(BIGS.has(P)){ const sh = `BigInt((${b}) & 63)`; if(op === '<<') return {c: wrapBig(`(${a} << ${sh})`, P), t: P}; return {c: `(${a} >> ${sh})`, t: P}; }
      if(P === 'uint') return {c: op === '<<' ? `((${a} << ${b}) >>> 0)` : `(${a} >>> ${b})`, t: P};
      return {c: op === '<<' ? `(${a} << ${b})` : op === '>>>' ? `((${a} >>> ${b}) | 0)` : `(${a} >> ${b})`, t: P};
    }
    const P = this.promote(lt, rt);
    if(op === '|' || op === '&' || op === '^'){ if(FLTS.has(P)) this.err(`CS0019: Operator '${op}' cannot be applied to operands of type '${l.t}' and '${r.t}'`, n); }
    const a = this.numCv(l.c, lt, P), b = this.numCv(r.c, rt, P);
    let t = P;
    if((op === '|' || op === '&' || op === '^') && lt === rt && this.isEnumT(unn(l.t)) && unn(l.t) === unn(r.t)) t = unn(l.t);
    if(P === 'ulong' && (lt === 'long' && !(l.lit && l.v >= 0) || rt === 'long' && !(r.lit && r.v >= 0)) ) {}
    if(FLTS.has(P)){
      let c = `(${a} ${op} ${b})`; if(op === '%') c = `(${a} % ${b})`;
      if(P === 'float') c = `Math.fround${c}`; if(P === 'decimal') c = `$dm${c}`;
      return {c, t: P};
    }
    if(BIGS.has(P)){
      switch(op){
        case '+': case '-': case '*': return {c: wrapBig(`(${a} ${op} ${b})`, P), t};
        case '/': return {c: wrapBig(`$ldiv(${a}, ${b})`, P), t};
        case '%': return {c: `$lmod(${a}, ${b})`, t};
        case '&': case '|': case '^': return {c: P === 'ulong' ? `(${a} ${op} ${b})` : `(${a} ${op} ${b})`, t};
      }
    }
    switch(op){
      case '+': return {c: wrapInt(`${a} + ${b}`, P), t};
      case '-': return {c: wrapInt(`${a} - ${b}`, P), t};
      case '*': return {c: P === 'int' ? `Math.imul(${a}, ${b})` : P === 'uint' ? `(Math.imul(${a}, ${b}) >>> 0)` : wrapInt(`${a} * ${b}`, P), t};
      case '/': return {c: P === 'uint' ? `$udiv(${a}, ${b})` : `$idiv(${a}, ${b})`, t};
      case '%': return {c: P === 'uint' ? `$umod(${a}, ${b})` : `$imod(${a}, ${b})`, t};
      case '&': return {c: P === 'uint' ? `((${a} & ${b}) >>> 0)` : `(${a} & ${b})`, t};
      case '|': return {c: P === 'uint' ? `((${a} | ${b}) >>> 0)` : `(${a} | ${b})`, t};
      case '^': return {c: P === 'uint' ? `((${a} ^ ${b}) >>> 0)` : `(${a} ^ ${b})`, t};
    }
  },
  findOp(op, l, r){
    const seen = new Set();
    for(const t of r ? [l.t, r.t] : [l.t]){
      const i = this.info(t); if(!i || seen.has(i)) continue; seen.add(i);
      for(const b of this.bases(i, this.tmap(t))) for(const o of b.info.ops){
        if(o.op !== op || o.conv) continue;
        const ps = o.params; if(ps.length !== (r ? 2 : 1)) continue;
        if(this.convCost(l.t, ps[0].t, l) < Infinity && (!r || this.convCost(r.t, ps[1].t, r) < Infinity)) return o;
      }
    }
    return null;
  },
  binEx(n, hint){
    const op = n.op;
    if(op === '&&' || op === '||'){ const l = this.ex(n.l, 'bool'), r = this.ex(n.r, 'bool'); for(const x of [l, r]) if(unn(x.t) !== 'bool' && x.t !== 'dynamic' && x.t !== 'object' && !this.isTV(x.t)) this.err(`CS0019: Operator '${op}' cannot be applied to operands of type '${l.t}' and '${r.t}'`, n); return {c: `(${l.c} ${op} ${r.c})`, t: 'bool'}; }
    if(op === '??'){
      const l = this.ex(n.l, hint); const lt = l.t === 'null' ? null : unn(l.t); const r = this.ex(n.r, lt || hint);
      if(l.t === 'null') return {c: `(null ?? ${r.c})`, t: r.t};
      if(!isNullable(l.t) && !this.isRefT(l.t) && !this.isTV(l.t) && l.t !== 'dynamic') this.err(`CS0019: Operator '??' cannot be applied to operands of type '${l.t}' and '${r.t}'`, n);
      const rt = isNullable(r.t) ? r.t : null; const t = rt && lt === unn(rt) ? r.t : lt;
      return {c: `(${l.c} ?? ${this.cv(r, t, n.r)})`, t};
    }
    const l = this.ex(n.l), r = this.ex(n.r);
    if(l.mg || r.mg) this.err(`CS0019: Operator '${op}' cannot be applied to a method group`, n);
    const uo = this.findOp(op, l, r);
    if(uo){ const ps = uo.params; return {c: `${uo.cls.js}.$op${OPNAMES[op]}${uo.idx}(${this.cv(l, ps[0].t, n.l)}, ${this.cv(r, ps[1].t, n.r)})`, t: uo.ret}; }
    const lt = unn(l.t), rt = unn(r.t);
    if(op === '==' || op === '!=') return this.eqEx(op, l, r, n);
    if(op === '+' && (lt === 'string' || rt === 'string')){
      if(l.t === 'void' || r.t === 'void') this.err(`CS0019: Operator '+' cannot be applied to operands of type 'void'`, n);
      return {c: `(${this.toStr(l)} + ${this.toStr(r)})`, t: 'string'};
    }
    if(op === '<' || op === '>' || op === '<=' || op === '>='){
      const lu = this.under(lt), ru = this.under(rt);
      if(lu === 'char' && ru === 'char') return {c: `(${l.c} ${op} ${r.c})`, t: 'bool'};
      if(this.dynOp(l, r)) return {c: `$dop(${lq(op)}, ${l.c}, ${r.c})`, t: 'bool'};
      const P = this.promote(lu, ru); if(!(isNumT(lu) || lu === 'char') || !(isNumT(ru) || ru === 'char')) this.err(`CS0019: Operator '${op}' cannot be applied to operands of type '${l.t}' and '${r.t}'`, n);
      return {c: `(${this.numCv(l.c, lu, P)} ${op} ${this.numCv(r.c, ru, P)})`, t: 'bool'};
    }
    if((op === '&' || op === '|' || op === '^') && lt === 'bool' && rt === 'bool'){ return {c: op === '^' ? `(${l.c} !== ${r.c})` : `!!(${l.c} ${op} ${r.c})`, t: 'bool'}; }
    if(this.dynOp(l, r)) return {c: `$dop(${lq(op)}, ${l.c}, ${r.c})`, t: 'dynamic'};
    if(op === '+' || op === '-'){ if(isFn(lt) && isFn(rt) || lt === 'null' ) this.err('CS9999: delegate combination is not supported by this compiler', n); }
    return this.arith(op, l, r, n);
  },
  dynOp(l, r){ const d = t => t === 'dynamic' || this.isTV(t) || t === 'object'; return d(unn(l.t)) || d(unn(r.t)); },
  eqEx(op, l, r, n){
    const neg = op === '!=', J = neg ? '!==' : '===';
    const lt = unn(l.t), rt = unn(r.t);
    if(l.t === 'null' && r.t === 'null') return {c: neg ? 'false' : 'true', t: 'bool'};
    if(l.t === 'null' || r.t === 'null'){ const x = l.t === 'null' ? r : l; if(!this.isRefT(x.t) && !isNullable(x.t) && !this.isTV(x.t) && x.t !== 'dynamic') { /* comparing value type with null: always false */ } return {c: `(${x.c} ${neg ? '!=' : '=='} null)`, t: 'bool'}; }
    const lu = this.under(lt), ru = this.under(rt);
    const ln = isNumT(lu) || lu === 'char', rn = isNumT(ru) || ru === 'char';
    if(ln && rn){ if(lu === 'char' && ru === 'char') return {c: `(${l.c} ${J} ${r.c})`, t: 'bool'}; const P = this.promote(lu, ru); return {c: `(${this.numCv(l.c, lu, P)} ${J} ${this.numCv(r.c, ru, P)})`, t: 'bool'}; }
    if(lt === 'string' && rt === 'string' || lt === 'bool' && rt === 'bool') return {c: `(${l.c} ${J} ${r.c})`, t: 'bool'};
    if((lt === 'string' && (rn || rt === 'bool')) || (rt === 'string' && (ln || lt === 'bool')) || (ln && rt === 'bool') || (lt === 'bool' && rn)) this.err(`CS0019: Operator '${op}' cannot be applied to operands of type '${l.t}' and '${r.t}'`, n);
    const li = this.info(lt), ri = this.info(rt);
    if(li && ri && li.kind !== 'interface' && ri.kind !== 'interface' && !this.isSub(lt, rt) && !this.isSub(rt, lt) && li.kind !== 'struct') this.err(`CS0019: Operator '${op}' cannot be applied to operands of type '${l.t}' and '${r.t}'`, n);
    if(isTup(lt) || (li && (li.decl.rec || li.kind === 'struct')) || this.isTV(lt) || lt === 'dynamic' || rt === 'dynamic') return {c: neg ? `!$eq(${l.c}, ${r.c})` : `$eq(${l.c}, ${r.c})`, t: 'bool'};
    return {c: `(${l.c} ${J} ${r.c})`, t: 'bool'};
  },
  condEx(n, hint){
    const c = this.cond(n.c); const a = this.ex(n.a, hint), b = this.ex(n.b, hint || (a.t !== 'null' ? a.t : null));
    let t;
    if(a.t === b.t) t = a.t;
    else if(a.t === 'null') t = this.isRefT(b.t) || isNullable(b.t) ? b.t : b.t + '?';
    else if(b.t === 'null') t = this.isRefT(a.t) || isNullable(a.t) ? a.t : a.t + '?';
    else if(this.convCost(b.t, a.t, b) < Infinity && this.convCost(a.t, b.t, a) === Infinity) t = a.t;
    else if(this.convCost(a.t, b.t, a) < Infinity && this.convCost(b.t, a.t, b) === Infinity) t = b.t;
    else if(isNumT(unn(a.t)) && isNumT(unn(b.t))) t = this.promote(unn(a.t), unn(b.t));
    else if(this.convCost(b.t, a.t, b) < Infinity) t = a.t; else if(this.convCost(a.t, b.t, a) < Infinity) t = b.t;
    else if(hint && this.convCost(a.t, hint, a) < Infinity && this.convCost(b.t, hint, b) < Infinity) t = hint;
    else this.err(`CS0173: Type of conditional expression cannot be determined because there is no implicit conversion between '${a.t}' and '${b.t}'`, n);
    return {c: `(${c} ? ${this.cv(a, t, n.a)} : ${this.cv(b, t, n.b)})`, t};
  },
  unEx(n, hint){
    const op = n.op;
    if(op === '++' || op === '--') return this.incEx(n, true);
    const x = this.ex(n.x, hint);
    const uo = this.findOp(op, x, null);
    if(uo) return {c: `${uo.cls.js}.$op${OPNAMES[op]}${uo.idx}(${x.c})`, t: uo.ret};
    const t = this.under(unn(x.t));
    if(op === '!'){ if(unn(x.t) !== 'bool' && !this.isTV(x.t) && x.t !== 'dynamic' && x.t !== 'object') this.err(`CS0023: Operator '!' cannot be applied to operand of type '${x.t}'`, n); return {c: `!${x.c}`, t: 'bool'}; }
    if(x.t === 'dynamic' || this.isTV(x.t)) return {c: `$dop1(${lq(op)}, ${x.c})`, t: 'dynamic'};
    if(!(isNumT(t) || t === 'char')) this.err(`CS0023: Operator '${op}' cannot be applied to operand of type '${x.t}'`, n);
    const P = this.promote(t, 'int'); const c = this.numCv(x.c, t, P);
    if(op === '+') return {c, t: P};
    if(op === '-'){ if(P === 'ulong' || P === 'uint') this.err(`CS0023: Operator '-' cannot be applied to operand of type '${x.t}'`, n); if(BIGS.has(P)) return {c: wrapBig(`(-${c})`, P), t: P}; if(P === 'int') return {c: `(-${c} | 0)`, t: P}; return {c: `(-${c})`, t: P}; }
    if(op === '~'){ if(FLTS.has(P)) this.err(`CS0023: Operator '~' cannot be applied to operand of type '${x.t}'`, n); if(P === 'ulong') return {c: `BigInt.asUintN(64, ~${c})`, t: P}; if(P === 'uint') return {c: `(~${c} >>> 0)`, t: P}; return {c: `(~${c})`, t: this.isEnumT(unn(x.t)) ? unn(x.t) : P}; }
  },
  incEx(n, pre){
    const lv = this.lvRef(n.x); const t = lv.t; const u = this.under(unn(t)); const d = n.op === '++' ? '+' : '-';
    if(!(isNumT(u) || u === 'char')) this.err(`CS0023: Operator '${n.op}' cannot be applied to operand of type '${t}'`, n);
    const one = {c: BIGS.has(u) ? '1n' : '1', t: u === 'char' ? 'int' : u};
    const upd = (g) => { const base = {c: g, t: u === 'char' ? 'char' : u}; if(u === 'char') return `String.fromCharCode(${g}.charCodeAt(0) ${d} 1)`; if(FLTS.has(u)) return u === 'float' ? `Math.fround(${g} ${d} 1)` : u === 'decimal' ? `$dm(${g} ${d} 1)` : `(${g} ${d} 1)`; return this.arith(d, base, one).c; };
    const nul = isNullable(t);
    return {c: this.pre(lv, lv.set(nul ? `$nn(${lv.get}, v => ${upd('v')})` : upd(lv.get))), t, post: false};
  },
  postEx(n){
    const lv = this.lvRef(n.x); const t = lv.t; const u = this.under(unn(t)); const d = n.op === '++' ? '+' : '-';
    if(!(isNumT(u) || u === 'char')) this.err(`CS0023: Operator '${n.op}' cannot be applied to operand of type '${t}'`, n);
    const tv = this.tmp(); const one = {c: BIGS.has(u) ? '1n' : '1', t: u === 'char' ? 'int' : u};
    let upd; if(u === 'char') upd = `String.fromCharCode(${tv}.charCodeAt(0) ${d} 1)`; else if(FLTS.has(u)) upd = u === 'decimal' ? `$dm(${tv} ${d} 1)` : u === 'float' ? `Math.fround(${tv} ${d} 1)` : `(${tv} ${d} 1)`; else upd = this.arith(d, {c: tv, t: u}, one).c;
    return {c: `(${lv.pre ? lv.pre + ', ' : ''}${tv} = ${lv.get}, ${lv.set(upd)}, ${tv})`, t};
  },
  asgEx(n, discard){
    const op = n.op;
    if(n.l.k === 'tuple'){ // (a, b) = ...
      const r = this.ex(n.r); const tv = this.tmp(); const els = isTup(r.t) ? tupEls(r.t) : null; let code = `${tv} = ${r.c}`;
      n.l.items.forEach((it, i) => { const lv = this.lvRef(it.e); code += `, ${lv.pre ? lv.pre + ', ' : ''}${lv.set(els ? this.cv({c: `${tv}[${i}]`, t: els[i].t}, lv.t) : `${tv}[${i}]`)}`; });
      return {c: `(${code})`, t: r.t};
    }
    if(n.l.k === 'id' && n.l.n === '_' && !this.lookup('_')){ const r = this.ex(n.r); return {c: `(${r.c})`, t: r.t}; }
    const lv = this.lvRef(n.l);
    if(op === '='){
      const r = n.r.k === 'arrlit' ? this.arrLit(n.r, lv.t) : this.ex(n.r, lv.t);
      return {c: this.pre(lv, lv.set(this.cv(r, lv.t, n.r))), t: lv.t};
    }
    if(op === '??='){ const r = this.ex(n.r, unn(lv.t)); return {c: this.pre(lv, `${lv.get} ?? ${lv.set(this.cv(r, lv.t, n.r))}`), t: lv.t}; }
    const bop = op.slice(0, -1); const r = this.ex(n.r);
    const cur = {c: lv.get, t: lv.t};
    const lt = unn(lv.t);
    if(lt === 'string' && bop === '+') return {c: this.pre(lv, lv.set(`${this.toStr(cur)} + ${this.toStr(r)}`)), t: 'string'};
    const uo = this.findOp(bop, cur, r); if(uo) return {c: this.pre(lv, lv.set(`${uo.cls.js}.$op${OPNAMES[bop]}${uo.idx}(${lv.get}, ${this.cv(r, uo.params[1].t, n.r)})`)), t: lv.t};
    if(lt === 'bool' && (bop === '&' || bop === '|' || bop === '^')) return {c: this.pre(lv, lv.set(bop === '^' ? `${lv.get} !== ${r.c}` : `!!(${lv.get} ${bop} ${r.c})`)), t: 'bool'};
    if(this.dynOp(cur, r)) return {c: this.pre(lv, lv.set(`$dop(${lq(bop)}, ${lv.get}, ${r.c})`)), t: lv.t};
    if(isFn(lt)) this.err('CS9999: delegate combination (+=, -=) is not supported by this compiler', n);
    const res = this.arith(bop, cur, r, n);
    const back = this.numCv(res.c, res.t, lt);
    return {c: this.pre(lv, lv.set(isNullable(lv.t) ? `$nn(${lv.get}, v => ${this.numCv(this.arith(bop, {c: 'v', t: lt}, r, n).c, res.t, lt)})` : back)), t: lv.t};
  },
  castEx(n){
    const t = this.normT(n.t); const r = this.ex(n.x, t);
    if(r.mg) return {c: this.mgCode(r, t, n), t};
    return {c: this.explicitCv(r, t, n), t};
  },
  istrEx(n){
    let out = []; let cur = '';
    for(const p of n.parts){
      if(typeof p === 'string'){ out.push(lq(p)); continue; }
      const r = this.ex(p.e);
      if(p.fmt !== null || p.align !== null){
        let c;
        if(p.fmt !== null && p.fmt !== undefined) c = `$fmtv(${r.c}, ${lq(p.fmt)}${r.t === 'char' || r.t === 'string' ? '' : ''})`; else c = this.toStr(r);
        if(p.align !== null && p.align !== undefined) c = `$pad(${c}, ${p.align})`;
        out.push(c);
      } else out.push(this.toStr(r));
    }
    if(!out.length) return {c: '""', t: 'string', lit: true, v: ''};
    if(out.length === 1) return {c: out[0].startsWith('"') ? out[0] : `("" + ${out[0]})`, t: 'string'};
    return {c: `(${out.join(' + ')})`, t: 'string'};
  }
});
const KEYOF = {Int32: 'int', Int64: 'long', Double: 'double', Boolean: 'bool', String: 'string', Char: 'char', Decimal: 'decimal', Single: 'float', Byte: 'byte', SByte: 'sbyte', Int16: 'short', UInt16: 'ushort', UInt32: 'uint', UInt64: 'ulong', float: 'float', object: 'object', Object: 'object', MathF: 'Math'};
const STATP = {
  Math: {PI: ['double', 'Math.PI'], E: ['double', 'Math.E'], Tau: ['double', '(2*Math.PI)']},
  int: {MaxValue: ['int', '2147483647'], MinValue: ['int', '(-2147483648)']}, uint: {MaxValue: ['uint', '4294967295'], MinValue: ['uint', '0']},
  long: {MaxValue: ['long', '9223372036854775807n'], MinValue: ['long', '(-9223372036854775808n)']}, ulong: {MaxValue: ['ulong', '18446744073709551615n'], MinValue: ['ulong', '0n']},
  short: {MaxValue: ['short', '32767'], MinValue: ['short', '(-32768)']}, ushort: {MaxValue: ['ushort', '65535'], MinValue: ['ushort', '0']}, byte: {MaxValue: ['byte', '255'], MinValue: ['byte', '0']}, sbyte: {MaxValue: ['sbyte', '127'], MinValue: ['sbyte', '(-128)']},
  double: {MaxValue: ['double', 'Number.MAX_VALUE'], MinValue: ['double', '(-Number.MAX_VALUE)'], Epsilon: ['double', '5e-324'], NaN: ['double', 'NaN'], PositiveInfinity: ['double', 'Infinity'], NegativeInfinity: ['double', '(-Infinity)']},
  float: {MaxValue: ['float', '3.4028234663852886e+38'], MinValue: ['float', '(-3.4028234663852886e+38)'], Epsilon: ['float', '1.401298464324817e-45'], NaN: ['float', 'NaN'], PositiveInfinity: ['float', 'Infinity'], NegativeInfinity: ['float', '(-Infinity)']},
  decimal: {MaxValue: ['decimal', '7.922816251426434e+28'], MinValue: ['decimal', '(-7.922816251426434e+28)'], Zero: ['decimal', '0'], One: ['decimal', '1']},
  char: {MaxValue: ['char', '"\\uffff"'], MinValue: ['char', '"\\0"']},
  string: {Empty: ['string', '""']},
  Environment: {NewLine: ['string', '"\\n"'], ProcessorCount: ['int', '4'], TickCount: ['int', '(Date.now()|0)'], TickCount64: ['long', 'BigInt(Date.now())'], CurrentDirectory: ['string', '"/app"'], MachineName: ['string', '"localhost"'], UserName: ['string', '"user"'], OSVersion: ['string', '"Linux"'], Is64BitProcess: ['bool', 'true']},
  DateTime: {Now: ['DateTime', '$DT.now()'], UtcNow: ['DateTime', '$DT.now()'], Today: ['DateTime', '$DT.today()'], MinValue: ['DateTime', '$DT.min()'], MaxValue: ['DateTime', '$DT.max()']},
  TimeSpan: {Zero: ['TimeSpan', 'new $TS(0)']},
  Random: {Shared: ['Random', '$ST.Random.Shared']},
  Console: {Error: ['ConsoleWriter', '$ST.Console.Error'], Out: ['ConsoleWriter', '$ST.Console.Out'], In: ['ConsoleWriter', '$ST.Console.In'], ForegroundColor: ['object', '$ST.Console.$dummy'], BackgroundColor: ['object', '$ST.Console.$dummy'], Title: ['string', '""'], OutputEncoding: ['object', '$ST.Console.$dummy'], InputEncoding: ['object', '$ST.Console.$dummy'], KeyAvailable: ['bool', 'false'], CursorLeft: ['int', '0'], CursorTop: ['int', '0'], WindowWidth: ['int', '120'], WindowHeight: ['int', '30']},
  BigInteger: {Zero: ['BigInteger', '0n'], One: ['BigInteger', '1n'], MinusOne: ['BigInteger', '(-1n)']},
  Guid: {Empty: ['Guid', '$ST.Guid.Empty']},
  StringComparison: {Ordinal: ['int', '0'], OrdinalIgnoreCase: ['int', '1'], CurrentCulture: ['int', '0'], CurrentCultureIgnoreCase: ['int', '1'], InvariantCulture: ['int', '0'], InvariantCultureIgnoreCase: ['int', '1']},
  MidpointRounding: {ToEven: ['int', '0'], AwayFromZero: ['int', '1'], ToZero: ['int', '2'], ToNegativeInfinity: ['int', '3'], ToPositiveInfinity: ['int', '4']},
  StringSplitOptions: {None: ['int', '0'], RemoveEmptyEntries: ['int', '1'], TrimEntries: ['int', '2']},
  CultureInfo: {InvariantCulture: ['object', 'null'], CurrentCulture: ['object', 'null']},
  Timeout: {Infinite: ['int', '(-1)']},
  StringComparer: {Ordinal: ['object', 'null'], OrdinalIgnoreCase: ['object', 'null']},
  GC: {}, Stopwatch: {Frequency: ['long', '1000000000n']},
  DayOfWeek: {Sunday: ['DayOfWeek', '0'], Monday: ['DayOfWeek', '1'], Tuesday: ['DayOfWeek', '2'], Wednesday: ['DayOfWeek', '3'], Thursday: ['DayOfWeek', '4'], Friday: ['DayOfWeek', '5'], Saturday: ['DayOfWeek', '6']},
  ConsoleColor: new Proxy({}, {get: (o, k) => ['int', '0']}), ConsoleKey: new Proxy({}, {get: (o, k) => ['int', '0']}),
};
for(const k of Object.keys(STATP)) if(!STATIC_TYPES.has(k)) STATIC_TYPES.add(k);
// linq: name -> function(g, T, args[{c,t,node}], n) => [ret, ...hints]
const LINQ = {};
(function(){
  const S = (name, ...d) => { LINQ[name] = d; };
  S('Where', 'IEnumerable<T>', 'Func<T,bool>'); S('Select', 'IEnumerable<R>', 'Func<T,R>'); S('SelectMany', 'IEnumerable<R>', 'Func<T,IEnumerable<R>>');
  for(const n of ['OrderBy', 'OrderByDescending', 'ThenBy', 'ThenByDescending']) S(n, 'IEnumerable<T>', 'Func<T,K>');
  S('Order', 'IEnumerable<T>'); S('OrderDescending', 'IEnumerable<T>');
  S('GroupBy', 'IEnumerable<IGrouping<K,T>>', 'Func<T,K>', 'Func<T,E>');
  S('ToList', 'List<T>'); S('ToArray', 'T[]'); S('ToHashSet', 'HashSet<T>'); S('AsEnumerable', 'IEnumerable<T>'); S('AsReadOnly', 'List<T>');
  S('ToDictionary', 'Dictionary<K,T>', 'Func<T,K>', 'Func<T,V>');
  S('Count', 'int', 'Func<T,bool>'); S('LongCount', 'long', 'Func<T,bool>'); S('Any', 'bool', 'Func<T,bool>'); S('All', 'bool', 'Func<T,bool>');
  for(const n of ['First', 'FirstOrDefault', 'Last', 'LastOrDefault', 'Single', 'SingleOrDefault']) S(n, 'T', 'Func<T,bool>');
  S('Contains', 'bool'); S('Distinct', 'IEnumerable<T>'); S('Take', 'IEnumerable<T>'); S('Skip', 'IEnumerable<T>'); S('TakeLast', 'IEnumerable<T>'); S('SkipLast', 'IEnumerable<T>');
  S('TakeWhile', 'IEnumerable<T>', 'Func<T,bool>'); S('SkipWhile', 'IEnumerable<T>', 'Func<T,bool>'); S('Reverse', 'IEnumerable<T>');
  for(const n of ['Concat', 'Union', 'Intersect', 'Except']) S(n, 'IEnumerable<T>');
  S('ElementAt', 'T'); S('ElementAtOrDefault', 'T'); S('SequenceEqual', 'bool'); S('DefaultIfEmpty', 'IEnumerable<T>'); S('Append', 'IEnumerable<T>'); S('Prepend', 'IEnumerable<T>');
  S('Chunk', 'IEnumerable<T[]>'); S('MinBy', 'T', 'Func<T,K>'); S('MaxBy', 'T', 'Func<T,K>'); S('DistinctBy', 'IEnumerable<T>', 'Func<T,K>');
  S('Sum', '$num', 'Func<T,N>'); S('Min', '$num', 'Func<T,N>'); S('Max', '$num', 'Func<T,N>'); S('Average', 'double', 'Func<T,N>');
  S('Zip', 'IEnumerable<(T,U)>'); S('Aggregate', '$agg'); S('Cast', 'IEnumerable<R>'); S('OfType', 'IEnumerable<R>'); S('ForEach', 'void', 'Func<T,void>');
  S('Join', 'IEnumerable<R>'); S('ToLookup', 'Dictionary<K,List<T>>', 'Func<T,K>'); S('Index', 'IEnumerable<(int,T)>'); S('CopyTo', 'void'); S('Exists', 'bool', 'Func<T,bool>');
})();
const SM = {};
const defS = (cls, names, ret) => { SM[cls] = SM[cls] || {}; for(const n of names.split(' ')) SM[cls][n] = ret; };
['Pow', 'Sqrt', 'Sin', 'Cos', 'Tan', 'Asin', 'Acos', 'Atan', 'Atan2', 'Sinh', 'Cosh', 'Tanh', 'Exp', 'Log', 'Log10', 'Log2', 'Cbrt', 'IEEERemainder', 'Asinh', 'Acosh', 'Atanh', 'FusedMultiplyAdd', 'ScaleB', 'CopySign'].forEach(n => { defS('Math', n, '$dbl'); });
defS('Math', 'Sign', 'int'); defS('Math', 'Floor Ceiling Truncate Round', '$flr'); defS('Math', 'Abs Max Min Clamp', '$prom'); defS('Math', 'DivRem BigMul', 'object'); defS('Math', 'IsNaN', 'bool');
defS('Console', 'WriteLine Write', '$con'); defS('Console', 'ReadLine', 'string'); defS('Console', 'Read', 'int'); defS('Console', 'Clear Beep SetCursorPosition ResetColor SetOut SetIn SetError OpenStandardInput', 'void'); defS('Console', 'ReadKey', 'ConsoleKeyInfo');
defS('Convert', 'ToInt32', 'int'); defS('Convert', 'ToInt64', 'long'); defS('Convert', 'ToInt16', 'short'); defS('Convert', 'ToByte', 'byte'); defS('Convert', 'ToSByte', 'sbyte'); defS('Convert', 'ToUInt32', 'uint'); defS('Convert', 'ToUInt64', 'ulong'); defS('Convert', 'ToUInt16', 'ushort');
defS('Convert', 'ToDouble ToSingle', 'double'); defS('Convert', 'ToDecimal', 'decimal'); defS('Convert', 'ToBoolean', 'bool'); defS('Convert', 'ToChar', 'char'); defS('Convert', 'ToString ToBase64String', 'string'); defS('Convert', 'FromBase64String', 'byte[]');
defS('string', 'IsNullOrEmpty IsNullOrWhiteSpace Equals', 'bool'); defS('string', 'Join Format Concat Copy Intern', 'string'); defS('string', 'Compare CompareOrdinal', 'int');
defS('char', 'IsDigit IsLetter IsLetterOrDigit IsUpper IsLower IsWhiteSpace IsPunctuation IsSymbol IsControl IsNumber IsAscii IsSeparator IsSurrogate IsAsciiDigit IsAsciiLetter IsAsciiLetterOrDigit IsAsciiLetterUpper IsAsciiLetterLower IsHexDigit', 'bool'); defS('char', 'ToUpper ToLower ToUpperInvariant ToLowerInvariant Parse', 'char'); defS('char', 'GetNumericValue', 'double'); defS('char', 'ToString ConvertFromUtf32', 'string'); defS('char', 'TryParse', 'bool');
for(const [k, t] of [['int', 'int'], ['long', 'long'], ['short', 'short'], ['byte', 'byte'], ['sbyte', 'sbyte'], ['uint', 'uint'], ['ulong', 'ulong'], ['ushort', 'ushort'], ['double', 'double'], ['float', 'float'], ['decimal', 'decimal'], ['bool', 'bool']]){
  defS(k, 'Parse', t); defS(k, 'TryParse', 'bool'); defS(k, 'IsNaN IsInfinity IsPositiveInfinity IsNegativeInfinity IsFinite IsEvenInteger IsOddInteger IsPositive IsNegative', 'bool'); defS(k, 'Max Min Abs', '$prom'); defS(k, 'CompareTo Equals', 'int'); defS(k, 'Sign', 'int');
}
defS('Array', 'Copy Fill Clear Resize ForEach', 'void'); defS('Array', 'Empty', '$empty'); defS('Array', 'BinarySearch IndexOf LastIndexOf', 'int'); defS('Array', 'Sort Reverse Find FindAll FindIndex FindLast FindLastIndex Exists TrueForAll ConvertAll', '$arr');
defS('Enum', 'Parse GetValues GetNames IsDefined TryParse ToObject GetName', '$enum');
defS('Environment', 'Exit FailFast', 'void'); defS('Environment', 'GetCommandLineArgs', 'string[]'); defS('Environment', 'GetEnvironmentVariable', 'string');
defS('DateTime', 'Parse', 'DateTime'); defS('DateTime', 'DaysInMonth', 'int'); defS('DateTime', 'IsLeapYear', 'bool'); defS('DateTime', 'TryParse', 'bool');
defS('TimeSpan', 'FromSeconds FromMilliseconds FromMinutes FromHours FromDays FromTicks', 'TimeSpan');
defS('Guid', 'NewGuid Parse', 'Guid'); defS('Task', 'Delay Run WhenAll WhenAny Yield', '$task'); defS('Task', 'FromResult', '$fromres'); defS('Thread', 'Sleep', 'void');
defS('GC', 'Collect SuppressFinalize', 'void'); defS('GC', 'GetTotalMemory', 'long'); defS('Stopwatch', 'StartNew', 'Stopwatch'); defS('Stopwatch', 'GetTimestamp', 'long');
defS('Enumerable', 'Range', 'IEnumerable<int>'); defS('Enumerable', 'Repeat', '$rep'); defS('Enumerable', 'Empty', '$empty1');
defS('Regex', 'IsMatch', 'bool'); defS('Regex', 'Replace Escape', 'string'); defS('Regex', 'Match', 'Match'); defS('Regex', 'Matches', 'List<Match>'); defS('Regex', 'Split', 'string[]');
defS('BigInteger', 'Parse Pow Abs Max Min GreatestCommonDivisor ModPow Multiply Add Subtract Divide Remainder Negate Log', '$big');
defS('Tuple', 'Create', '$tupc'); defS('Debug', 'Assert WriteLine Write Print Fail', 'void'); defS('Interlocked', 'Increment Decrement Add Exchange', '$inter'); defS('Path', 'Combine GetFileName GetExtension', 'string'); defS('File', 'Exists', 'bool');
defS('Random', 'Shared', 'Random'); defS('Comparer', 'Default', 'object'); defS('BitConverter', 'ToString', 'string'); defS('Buffer', 'BlockCopy', 'void'); defS('Thread', 'CurrentThread', 'Thread');
defS('Monitor', 'Enter Exit', 'void'); defS('Volatile', 'Read Write', 'object'); defS('Parallel', 'For ForEach Invoke', 'void'); defS('ThreadPool', 'QueueUserWorkItem', 'void'); defS('Marshal', 'SizeOf', 'int'); defS('Nullable', 'GetUnderlyingType', 'Type'); defS('Activator', 'CreateInstance', 'object'); defS('Object', 'ReferenceEquals Equals', 'bool'); defS('object', 'ReferenceEquals Equals', 'bool'); defS('Process', 'GetCurrentProcess', 'object');

Object.assign(Gen.prototype, {
  // ---- argument handling ----
  mkArgs(args){
    return args.map(a => {
      const nd = a.e; const defer = !!a.mod || (nd && (nd.k === 'lambda' || nd.k === 'arrlit' || (nd.k === 'new' && !nd.t) || (nd.k === 'def' && !nd.t) || (nd.k === 'cond' && (nd.a.k === 'lambda' || nd.b.k === 'lambda'))));
      const o = {node: nd, name: a.name, mod: a.mod, decl: a.decl, discard: a.discard, defer, line: a.line};
      if(!defer) o.r = this.ex(nd);
      if(a.mod && a.mod !== 'out' && nd && nd.k !== 'lambda'){ const lv = this.lvRef(nd); o.lv = lv; o.defer = true; o.refT = lv.t; }
      return o;
    });
  },
  assignArgs(ps, args){
    const res = new Array(ps.length).fill(null); const pos = args.filter(a => !a.name), named = args.filter(a => a.name);
    let pi = 0;
    for(let i = 0; i < ps.length; i++){
      if(ps[i].isParams){
        const rest = pos.slice(pi); pi = pos.length;
        if(rest.length === 1 && rest[0].r && isArr(rest[0].r.t)) res[i] = {arg: rest[0]}; else res[i] = {pack: rest};
        continue;
      }
      if(pi < pos.length) res[i] = {arg: pos[pi++]};
    }
    if(pi < pos.length) return null;
    for(const a of named){ const i = ps.findIndex(p => p.n === a.name); if(i < 0 || res[i]) return null; res[i] = {arg: a}; }
    for(let i = 0; i < ps.length; i++) if(!res[i]){ if(ps[i].def) res[i] = {def: true}; else if(ps[i].isParams) res[i] = {pack: []}; else return null; }
    return res;
  },
  scoreCall(cand, args){
    const m = cand.m; const asg = this.assignArgs(m.params, args); if(!asg) return null;
    const saved = this.tvars; this.tvars = new Set([...saved, ...(m.tps || [])]);
    let total = 0;
    for(let i = 0; i < m.params.length && total < Infinity; i++){
      const p = m.params[i]; const pt = subst(p.t, cand.map); const a = asg[i];
      const sc = (ar, pty) => {
        if(ar.mod !== p.mod && !(ar.mod === 'ref' && p.mod === 'ref')) { if((ar.mod || p.mod) && !(ar.mod === 'in' && !p.mod)) return Infinity; }
        if(ar.defer){ const nd = ar.node; if(ar.mod) return 0; if(nd && nd.k === 'lambda') return isFn(pty) ? (fnParts(pty).ps.length === nd.params.length ? 0 : Infinity) : (pty === 'object' ? 8 : this.isTV(pty) ? 4 : Infinity); return 1; }
        return this.convCost(ar.r.t, pty, ar.r);
      };
      if(a.arg) { let pty = pt; if(p.isParams && isArr(pt) && !(a.arg.r && isArr(a.arg.r.t))) pty = elemOf(pt); total += sc(a.arg, pty); }
      else if(a.pack){ const et = isArr(pt) ? elemOf(pt) : pt; for(const x of a.pack) total += sc(x, et) + 1; }
    }
    this.tvars = saved; return total === Infinity ? null : {total, asg};
  },
  pickCall(cands, args, name, n){
    let best = null, tie = false;
    for(const c of cands){ const s = this.scoreCall(c, args); if(!s) continue; if(!best || s.total < best.s.total){ best = {c, s}; tie = false; } else if(s.total === best.s.total) tie = true; }
    if(!best){
      if(cands.length === 1){ const m = cands[0].m; const need = m.params.filter(p => !p.def && !p.isParams).length; if(args.length < need || args.length > m.params.length && !m.params.some(p => p.isParams)) this.err(`CS7036: There is no argument given that corresponds to the required parameter '${m.params[Math.min(args.length, m.params.length - 1)] ? m.params[args.length] ? m.params[args.length].n : m.params[0].n : ''}' of '${m.cls ? m.cls.name + '.' : ''}${name}'` , n); const bad = args.findIndex((a, i) => a.r && m.params[i] && this.convCost(a.r.t, subst(m.params[i].t, cands[0].map), a.r) === Infinity); if(bad >= 0) this.err(`CS1503: Argument ${bad + 1}: cannot convert from '${args[bad].r.t}' to '${m.params[bad].t}'`, n); }
      this.err(`CS1501: No overload for method '${name}' takes ${args.length} arguments`, n);
    }
    return best;
  },
  refCode(a, pt){
    if(a.discard) return '$R(() => null, v => {})';
    if(a.decl){ const t = a.decl.t === 'var' ? pt : this.normT(a.decl.t); const js = this.declare(a.decl.n, t, null, true); return `$R(() => ${js}, v => ${js} = v)`; }
    const lv = a.lv || this.lvRef(a.node); const c = `$R(() => ${lv.get}, v => ${lv.set('v')})`; return lv.pre ? `(${lv.pre}, ${c})` : c;
  },
  bindCall(cand, sel, args, targs, n, hintRet){
    const m = cand.m, asg = sel.asg; const tvs = new Set(m.tps || []); const binds = new Map();
    if(targs && targs.length) m.tps.forEach((t, i) => targs[i] && binds.set(t, this.normT(targs[i])));
    const ptOf = p => subst(p.t, cand.map);
    const codes = new Array(m.params.length);
    // pass 1: non-deferred args to bind type variables
    m.params.forEach((p, i) => { const a = asg[i]; const pt = ptOf(p); if(a.arg && a.arg.r && tvs.size) unify(p.isParams && !(isArr(a.arg.r.t)) && isArr(pt) ? elemOf(pt) : pt, a.arg.r.t, binds, tvs); if(a.pack && tvs.size) for(const x of a.pack) if(x.r) unify(isArr(pt) ? elemOf(pt) : pt, x.r.t, binds, tvs); });
    if(hintRet && tvs.size && m.ret) unify(subst(m.ret, cand.map), hintRet, new Map(), tvs);
    const fin = t => { let s = t; for(const [k, v] of binds) s = subst(s, new Map([[k, v]])); return s; };
    const unb = t => { const m2 = new Map(); for(const tv of tvs) if(!binds.has(tv)) m2.set(tv, '$?'); return m2.size ? subst(t, m2) : t; };
    const compile = (ar, pt, p) => {
      if(ar.mod){ return this.refCode(ar, fin(pt)); }
      if(ar.defer){
        const hint = unb(fin(pt)); const r = this.ex(ar.node, hint);
        if(tvs.size && r.t) unify(pt, r.t, binds, tvs);
        const ft = fin(pt); return this.cv(r, hasTV(ft, tvs) ? r.t : ft, ar.node);
      }
      const ft = fin(pt); return hasTV(ft, tvs) ? ar.r.c : this.cv(ar.r, ft, ar.node);
    };
    const hasTV = (t, s) => { for(const x of s) if(new RegExp('\\b' + x + '\\b').test(t)) return true; return false; };
    // pass 2: deferred (lambdas) in order
    m.params.forEach((p, i) => {
      const a = asg[i]; const pt = ptOf(p);
      if(a.arg){ const pty = p.isParams && isArr(pt) && !(a.arg.r && isArr(a.arg.r.t)) ? elemOf(pt) : pt; const c = compile(a.arg, pty, p); codes[i] = p.isParams && isArr(pt) && !(a.arg.r && isArr(a.arg.r.t)) ? `[${c}]` : c; }
      else if(a.pack){ const et = isArr(pt) ? elemOf(pt) : pt; codes[i] = `[${a.pack.map(x => compile(x, et, p)).join(', ')}]`; }
      else { const d = this.ex(p.def, fin(pt)); codes[i] = d.t === 'null' && !this.isRefT(pt) ? this.defv(pt) : this.cv(d, hasTV(fin(pt), tvs) ? d.t : fin(pt), p.def); }
    });
    let rt = fin(subst(m.ret || 'void', cand.map)); const m2 = new Map(); for(const tv of tvs) if(!binds.has(tv)) m2.set(tv, 'object'); if(m2.size) rt = subst(rt, m2);
    return {codes, rt, binds};
  },
  callUser(cands, recvCode, isStaticCall, argNodes, n, nc, targs, hint){
    const args = this.mkArgs(argNodes); const name = cands[0].m.name;
    const sel = this.pickCall(cands, args, name, n); const m = sel.c.m;
    if(!m.static && isStaticCall) this.err(`CS0120: An object reference is required for the non-static field, method, or property '${m.cls.name}.${name}'`, n);
    const bc = this.bindCall(sel.c, sel.s, args, targs, n, hint);
    let code;
    if(m.ext) code = `${m.cls.js}.${m.js}(${[recvCode].concat(bc.codes).join(', ')})`;
    else if(m.static) code = `${m.cls.js}.${m.js}(${bc.codes.join(', ')})`;
    else code = `${recvCode}${nc ? '?.' : '.'}${m.js}(${bc.codes.join(', ')})`;
    let rt = bc.rt; if(nc && !this.isRefT(rt) && rt !== 'void') rt = rt + '?';
    if(m.isYield && false) {}
    return {c: code, t: rt, call: true, m};
  },
  callEx(n, hint){
    const f = n.f;
    if(f.k === 'mem' && f.o.k === 'base'){
      const bt = this.cls.baseT; const cands = bt ? this.findMethods(bt, f.n) : [];
      if(cands.length) return this.callUser(cands, 'super', false, n.args, n, false, f.targs);
      const args = n.args.map(a => this.ex(a.e)); const rt = f.n === 'ToString' ? 'string' : f.n === 'GetHashCode' ? 'int' : f.n === 'Equals' ? 'bool' : 'object';
      return {c: `super.${f.n}(${args.map(a => a.c).join(', ')})`, t: rt};
    }
    const r = this.ex(f);
    if(r.localFn){ const lf = r.localFn.lf; const cand = {m: {name: f.n || 'local', params: lf.params, tps: lf.tps || [], ret: lf.ret, static: true, cls: null}, map: new Map()}; const args = this.mkArgs(n.args); const sel = this.pickCall([cand], args, r.localFn.js, n); const bc = this.bindCall(sel.c, sel.s, args, f.targs, n); return {c: `${r.c}(${bc.codes.join(', ')})`, t: bc.rt}; }
    if(r.mg){
      if(r.builtinStatic) return this.statCall(r.builtinStatic, r.mgName, n, hint);
      if(r.libRecv) return this.libCall(r.libRecv, r.mgName, n, hint, r.nc);
      if(r.fnRecv) return this.callDelegate(r.fnRecv, n);
      if(!r.mg.length) this.err(`CS0103: The name '${r.mgName}' does not exist in the current context`, n);
      if(r.staticCls || r.recvStatic && !r.recvCode && r.selfRecv === null && false) return this.callUser(r.mg, '', true, n.args, n, false, f.targs, hint);
      if(r.recvCode !== undefined) return this.callUser(r.mg, r.recvCode, false, n.args, n, r.nc, f.targs, hint);
      // implicit this / static
      const allStatic = r.mg.every(x => x.m.static);
      if(this.isStatic && !allStatic){ const args = this.mkArgs(n.args); const sel = this.pickCall(r.mg, args, r.mgName, n); if(!sel.c.m.static) this.err(`CS0120: An object reference is required for the non-static field, method, or property '${sel.c.m.cls.name}.${r.mgName}'`, n); }
      return this.callUser(r.mg, 'this', false, n.args, n, false, f.targs, hint);
    }
    if(isFn(r.t)) return this.callDelegate(r, n);
    if(r.t === 'dynamic' || this.isTV(r.t) || r.t === 'object') return {c: `${r.c}(${n.args.map(a => this.ex(a.e).c).join(', ')})`, t: 'dynamic'};
    this.err(`CS1955: Non-invocable member '${f.n || f.k}' cannot be used like a method`, n);
  },
  callDelegate(r, n){
    const {ps, r: rt} = fnParts(unn(r.t)); const args = n.args.map((a, i) => { const x = this.ex(a.e, ps[i]); return ps[i] ? this.cv(x, ps[i], a.e) : x.c; });
    if(args.length !== ps.length) this.err(`CS1593: Delegate 'Func' does not take ${args.length} arguments`, n);
    return {c: `${r.c}(${args.join(', ')})`, t: rt};
  },
  mgCode(r, to, n){
    if(r.localFn) return r.c;
    if(!isFn(to)) this.err(`CS0428: Cannot convert method group '${r.mgName}' to non-delegate type '${to}'`, n);
    const {ps} = fnParts(to); const names = ps.map((_, i) => 'a' + i).join(', ');
    if(r.builtinStatic) return `(${names}) => $ST.${r.builtinStatic}.${r.mgName}(${names})`;
    if(r.libRecv){ const lr = r.libRecv; return `(${names}) => ${this.libCallCode(lr, r.mgName, names)}`; }
    if(r.fnRecv) return r.fnRecv.c;
    const cands = r.mg.filter(x => x.m.params.length === ps.length); if(!cands.length) this.err(`CS0123: No overload for '${r.mgName}' matches delegate '${to}'`, n);
    const pick = cands.find(x => x.m.params.every((p, i) => this.convCost(ps[i], subst(p.t, x.map)) < Infinity)) || cands[0]; const m = pick.m;
    if(m.static) return `(${names}) => ${m.cls.js}.${m.js}(${names})`;
    return `(${names}) => ${r.recvCode || 'this'}.${m.js}(${names})`;
  },
  libCallCode(r, name, argNames){ const t = unn(r.t); if(t === 'string') return `$S.${name}(${r.c}, ${argNames})`; if(isArr(t) || gp(t).n === 'List') return `$A.${name}(${r.c}, ${argNames})`; return `${r.c}.${name}(${argNames})`; },
  resolveCtor(info, argNodes, line, map, chained){
    const cands = this.ctorsOf(info).map(c => ({m: {name: info.name, params: c.params, tps: [], ret: 'void', static: false, cls: info, idx: c.idx}, map, ctor: c}));
    const args = this.mkArgs(argNodes);
    if(info.kind === 'struct' && !argNodes.length && !info.ctors.length) return {ctor: cands[0].ctor, args: ''};
    const sel = this.pickCall(cands, args, info.name, {line});
    const bc = this.bindCall(sel.c, sel.s, args, null, {line});
    return {ctor: sel.c.ctor, args: bc.codes.join(', ')};
  },
  // ---- new ----
  newEx(n, hint){
    let t = n.t ? this.normT(n.t) : (hint ? unn(hint) : null);
    if(!t) this.err("CS8754: There is no target type for 'new()'", n);
    const g = gp(t); const info = this.types.get(g.n);
    if(info){
      if(info.kind === 'interface' || info.decl.mods && info.decl.mods.has('abstract')) this.err(`CS0144: Cannot create an instance of the abstract type or interface '${info.name}'`, n);
      let code;
      if(info.kind === 'struct' && !info.ctors.length && !n.args.length) code = `new ${info.js}()`;
      else { const r = this.resolveCtor(info, n.args, n.line, this.tmap(t)); code = `new ${info.js}().$c${info.js}_${r.ctor.idx}(${r.args})`; }
      if(n.init){ const tmp = this.tmp(); code = `(${tmp} = ${code}, ${this.initItems(tmp, t, n.init)}${tmp})`; }
      return {c: code, t, fresh: true};
    }
    if(isFn(t)){ const r = this.ex(n.args[0].e); return {c: this.cv(r, t, n), t}; }
    const args = n.args.map(a => this.ex(a.e)); let code;
    const A = i => args[i] ? args[i].c : '';
    switch(g.n){
      case 'List': code = !args.length || isNumT(unn(args[0].t)) ? '[]' : `$arr(${A(0)}).slice()`; break;
      case 'Dictionary': case 'SortedDictionary': case 'SortedList': { const cls = g.n === 'Dictionary' ? '$Dict' : '$SDict'; const a0 = args[0]; code = !a0 || isNumT(unn(a0.t)) || !isFn(a0.t) && !elemOfIter(a0.t) ? `new ${cls}()` : isFn(a0.t) ? `new ${cls}(null, ${a0.c})` : `${cls}.from(${a0.c}${g.n === 'Dictionary' ? '' : ''})`; break; }
      case 'HashSet': case 'SortedSet': { const cls = g.n === 'HashSet' ? '$Set' : '$SSet'; const a0 = args[0]; code = !a0 || isNumT(unn(a0.t)) ? `new ${cls}()` : isFn(a0.t) ? `new ${cls}(null, ${a0.c})` : `new ${cls}(${a0.c}${args[1] && isFn(args[1].t) ? ', ' + args[1].c : ''})`; break; }
      case 'Queue': code = `new $Queue(${args[0] && !isNumT(unn(args[0].t)) ? A(0) : ''})`; break;
      case 'Stack': code = `new $Stack(${args[0] && !isNumT(unn(args[0].t)) ? A(0) : ''})`; break;
      case 'LinkedList': code = `new $LL(${A(0)})`; break;
      case 'PriorityQueue': code = `new $PQ(${args.length && isFn(args[args.length - 1].t) ? args[args.length - 1].c : ''})`; break;
      case 'StringBuilder': code = `new $SB(${args[0] && unn(args[0].t) === 'string' ? A(0) : ''})`; break;
      case 'Random': code = `new $Rnd(${A(0)})`; break;
      case 'Stopwatch': code = 'new $SW()'; break;
      case 'DateTime': code = `new $DT(${args.map(a => a.c).join(', ')})`; break;
      case 'TimeSpan': code = `$TS.make(${args.map(a => a.c).join(', ')})`; break;
      case 'KeyValuePair': code = `new $KVP(${A(0)}, ${A(1)})`; break;
      case 'Lazy': code = `new $Lazy(${A(0)})`; break;
      case 'object': code = 'new $Obj()'; break;
      case 'string': code = `$ST.string.New(${args.map(a => a.c).join(', ')})`; break;
      case 'BigInteger': code = args.length ? `BigInt(${A(0)})` : '0n'; break;
      case 'Regex': code = `new $Regex(${A(0)}, ${A(1) || 'undefined'})`; break;
      case 'Thread': code = `new $Thread(${A(0)})`; break;
      case 'Guid': code = '$ST.Guid.NewGuid()'; break;
      case 'CancellationTokenSource': code = '({Token: {}, Cancel(){}, IsCancellationRequested: false})'; break;
      default:
        if(this.isExc(t)){ code = `new ${g.n}(${args.map(a => a.c).join(', ')})`; break; }
        if(isNumT(g.n) || g.n === 'bool' || g.n === 'char'){ code = this.defv(g.n); break; }
        if(g.n === 'IEnumerable' || g.n === 'Task') { code = 'null'; break; }
        this.err(`CS0246: The type or namespace name '${g.n}' could not be found (are you missing a using directive or an assembly reference?)`, n);
    }
    if(n.init){ const tmp = this.tmp(); code = `(${tmp} = ${code}, ${this.initItems(tmp, t, n.init)}${tmp})`; }
    return {c: code, t, fresh: true};
  },
  initItems(tmp, t, init){
    let out = ''; const g = gp(unn(t));
    for(const it of init.items){
      if(it.n !== undefined){
        const f = this.findField(t, it.n); const mt = f ? f.t : 'dynamic';
        if(it.e && it.e.k === 'init') out += this.initItems(`${tmp}.${it.n}`, mt, it.e);
        else { const r = this.ex(it.e, mt); out += `${tmp}.${it.n} = ${f ? this.cv(r, mt, it.e) : r.c}, `; }
      } else if(it.key){
        const kt = g.n === 'Dictionary' || g.n === 'SortedDictionary' ? g.a[0] : 'int', vt = g.a[1] || g.a[0] || 'object';
        const k = this.ex(it.key, kt); const v = this.ex(it.e, vt); out += `${init.kind === 'obj' && (g.n === 'List') ? `$lst(${tmp}, ${k.c}, ${this.cv(v, vt)})` : `${tmp}.$set(${this.cv(k, kt)}, ${this.cv(v, vt)})`}, `;
      } else if(it.args){
        const ts = g.n === 'Dictionary' || g.n === 'SortedDictionary' ? g.a : [g.a[0], g.a[1]]; out += `${tmp}.Add(${it.args.map((a, i) => { const r = this.ex(a, ts[i]); return ts[i] ? this.cv(r, ts[i], a) : r.c; }).join(', ')}), `;
      } else {
        const info = this.info(t);
        if(info){ const cands = this.findMethods(t, 'Add'); if(!cands.length) this.err(`CS1061: '${t}' does not contain a definition for 'Add'`, init); const c = this.callUser(cands, tmp, false, [{e: it.e, line: init.line}], init, false, null); out += c.c + ', '; continue; }
        const et = g.a[0] || 'object'; const r = it.e.k === 'arrlit' ? this.arrLit(it.e, et) : this.ex(it.e, et); const cc = this.cv(r, et, it.e);
        out += g.n === 'List' ? `${tmp}.push(${cc}), ` : `${tmp}.Add(${cc}), `;
      }
    }
    return out;
  },
  // ---- arrays, tuples, anonymous ----
  arrLit(n, hint){
    let t = hint && hint !== 'var' ? unn(hint) : null; let et;
    const g = t ? gp(t) : null;
    if(t && isArr(t)) et = elemOf(t); else if(g && (g.n === 'List' || g.n === 'HashSet' || g.n === 'IEnumerable' || g.n === 'Queue' || g.n === 'Stack') && g.a.length === 1) et = g.a[0];
    const items = n.items.map(x => x.k === 'arrlit' ? {nested: true, node: x} : {r: this.ex(x, et), node: x});
    if(!et){
      const ts = items.filter(i => i.r && i.r.t !== 'null').map(i => i.r.t);
      if(!ts.length) et = 'object'; else if(ts.every(x => x === ts[0])) et = ts[0]; else if(ts.every(x => isNumT(unn(x)) || x === 'char')) et = ts.map(unn).reduce((a, b) => this.promote(a, b)); else { et = ts.find(a => ts.every(b => this.convCost(b, a) < Infinity)) || 'object'; }
      if(items.some(i => i.r && i.r.t === 'null') && !this.isRefT(et)) et += '?';
      t = et + '[]';
    }
    const codes = items.map(i => i.nested ? this.arrLit(i.node, et).c : this.cv(i.r, et, i.node));
    let code = `[${codes.join(', ')}]`; let rt = t;
    if(g && g.n === 'HashSet'){ code = `new $Set(${code})`; }
    if(g && (g.n === 'Queue')) code = `new $Queue(${code})`; if(g && g.n === 'Stack') code = `new $Stack(${code})`;
    return {c: code, t: rt || (et + '[]'), fresh: true};
  },
  newArr(n){
    if(n.init && !n.dims){ const t = n.at ? this.normT(n.at) : null; return this.arrLit(n.init, t); }
    const at = this.normT(n.at); const dims = n.dims.map(d => this.idxCode(d));
    const rank = dims.length; let inner = at; for(let i = 0; i < 1; i++){ const k = at.indexOf('['); }
    // element type after removing the first bracket group
    const first = at.indexOf('['); const baseT = at.slice(0, first); const rest = at.slice(at.indexOf(']', first) + 1); const et = baseT + rest;
    if(n.init){ return this.arrLit(n.init, at); }
    const dv = this.defv(et);
    const mk = this.isStructT(et) ? `() => ${dv}` : null;
    if(rank === 1) return {c: mk ? `$arrf(${dims[0]}, ${mk})` : `$arr(${dims[0]}, ${dv})`, t: at, fresh: true};
    return {c: `$arrN([${dims.join(', ')}], ${mk || `() => ${dv}`})`, t: at, fresh: true};
  },
  tupleEx(n, hint){
    const hs = hint && isTup(unn(hint)) ? tupEls(unn(hint)) : null;
    const rs = n.items.map((it, i) => this.ex(it.e, hs && hs[i] ? hs[i].t : null));
    const ts = rs.map((r, i) => (hs && hs[i] && this.convCost(r.t, hs[i].t, r) < Infinity) ? hs[i].t : (r.t === 'null' ? 'object' : r.t));
    const codes = rs.map((r, i) => this.cv(r, ts[i], n.items[i].e));
    const names = n.items.map((it, i) => it.name || (hs && hs[i] && hs[i].n) || null);
    const t = '(' + ts.map((x, i) => x + (names[i] ? ' ' + names[i] : '')).join(',') + ')';
    return {c: `[${codes.join(', ')}]`, t, fresh: true};
  },
  anonEx(n){
    this.anon = this.anon || new Map(); this.anonSig = this.anonSig || new Map();
    const fs = n.fields.map(f => { const r = this.ex(f.e); return {n: f.n, r, t: r.t === 'null' ? 'object' : r.t}; });
    const sig = fs.map(f => f.n + ':' + f.t).join(';'); let id = this.anonSig.get(sig);
    if(!id){ id = '$anon' + (this.anonSig.size + 1); this.anonSig.set(sig, id); this.anon.set(id, new Map(fs.map(f => [f.n, f.t]))); }
    return {c: `$anon({${fs.map(f => `${f.n}: ${this.cv(f.r, f.t)}`).join(', ')}})`, t: id, fresh: true};
  },
  // ---- lambdas ----
  lamEx(n, hint){
    let hps = null, hret = null;
    if(hint && isFn(unn(hint))){ const f = fnParts(unn(hint)); if(f.ps.length === n.params.length){ hps = f.ps; hret = f.r; } else if(hint) this.err(`CS1593: Delegate '${hint}' does not take ${n.params.length} arguments`, n); }
    const ps = n.params.map((p, i) => ({n: p.n, t: p.t ? this.normT(p.t) : (hps && !hps[i].includes('$?') ? hps[i] : 'object')}));
    const known = hret && !hret.includes('$?') ? hret : null;
    const body = n.block ? {block: n.block} : {expr: n.expr};
    const res = this.lambdaCode(ps, body, known, false, n.block ? this.hasYield(n.block) : false, true);
    return {c: res.c, t: mkFn(ps.map(p => p.t), res.rt), lam: true};
  },
  lambdaCode(ps, body, retT, isLocal, gen, wantType){
    const saved = this.fn, sbrk = this.brk; this.brk = [];
    this.fn = {hoist: [], names: saved ? saved.names : new Map(), rets: [], gen: !!gen, isLambda: true, retT: retT || null, inferRet: !retT, catchVar: null};
    this.pushScope(); const pn = ps.map(p => this.declare(p.n, p.t, p.mod));
    let code, rt = retT || 'void';
    if(body.expr){
      const r = this.ex(body.expr, retT && retT !== 'void' ? retT : null);
      if(retT === 'void' || (r.t === 'void')){ code = `{ ${this.fn.hoist.length ? 'let ' + this.fn.hoist.join(', ') + '; ' : ''}${r.c}; }`; rt = 'void'; }
      else { const c = retT ? this.cv(r, retT, body.expr) : r.c; rt = retT || (r.t === 'null' ? 'object' : r.t); code = this.fn.hoist.length ? `{ let ${this.fn.hoist.join(', ')}; return ${c}; }` : c; if(code.startsWith('{')) code = c.startsWith('{') ? `(${c})` : c; if(this.fn.hoist.length) code = `{ let ${this.fn.hoist.join(', ')}; return ${c}; }`; else if(c.startsWith('{') || c.startsWith('$anon') === false && /^\s*\{/.test(c)) code = `(${c})`; }
    } else {
      const inner = this.blockInner(body.block.b);
      if(!retT){ const rs = this.fn.rets.filter(x => x !== 'null'); rt = rs.length ? (rs.every(x => x === rs[0]) ? rs[0] : rs.every(x => isNumT(unn(x))) ? rs.reduce((a, b) => this.promote(a, b)) : rs[0]) : 'void'; }
      code = `{\n${this.fn.hoist.length ? 'let ' + this.fn.hoist.join(', ') + ';\n' : ''}${inner}}`;
    }
    this.popScope(); this.fn = saved; this.brk = sbrk;
    const arrow = `(${pn.join(', ')}) => ${code}`;
    if(gen) return `function* (${pn.join(', ')}) ${code}`;
    if(wantType) return {c: arrow, rt: rt === 'null' ? 'object' : rt};
    return arrow;
  },
  // ---- patterns & type tests ----
  typeTest(v, t, vt){
    t = unn(t); const g = gp(t);
    if(t === 'object' || t === 'dynamic') return `(${v} != null)`;
    if(t === 'string') return `(typeof ${v} === "string")`;
    if(t === 'char') return `(typeof ${v} === "string" && ${v}.length === 1)`;
    if(t === 'bool') return `(typeof ${v} === "boolean")`;
    if(t === 'int' || t === 'short' || t === 'byte' || t === 'sbyte' || t === 'uint' || t === 'ushort') return `Number.isInteger(${v})`;
    if(t === 'double' || t === 'float' || t === 'decimal') return `(typeof ${v} === "number")`;
    if(BIGS.has(t)) return `(typeof ${v} === "bigint")`;
    if(isArr(t) || g.n === 'List') return `Array.isArray(${v})`;
    if(isTup(t)) return `Array.isArray(${v})`;
    const i = this.types.get(g.n);
    if(i){ if(i.kind === 'enum') return `Number.isInteger(${v})`; if(i.kind === 'interface') return `$isI(${v}, ${lq(i.name)})`; return `(${v} instanceof ${i.js})`; }
    if(this.isExc(t)) return `(${v} instanceof ${g.n})`;
    if(g.n === 'Dictionary') return `(${v} instanceof $Dict)`; if(g.n === 'HashSet') return `(${v} instanceof $Set)`; if(g.n === 'StringBuilder') return `(${v} instanceof $SB)`;
    if(g.n === 'IComparable' || g.n === 'IEnumerable' || g.n === 'IDisposable') return `$isI(${v}, ${lq(g.n)})`;
    if(this.isTV(t)) return `(${v} != null)`;
    return `(${v} != null)`;
  },
  isEx(n){
    const r = this.ex(n.x); const tmp = this.simple(r.c) ? null : this.tmp(); const v = tmp || r.c;
    const code = this.pat(n.pat, v, r.t);
    return {c: tmp ? `(${tmp} = ${r.c}, ${code})` : `(${code})`, t: 'bool'};
  },
  patConst(p, v, vt){
    let e = p.e;
    if(e.k === 'id' || e.k === 'mem'){ const h = this.headOf(e); if(h && h.kind === 'type'){ return this.typeTest(v, h.t, vt); } }
    const r = this.ex(e, vt);
    if(r.t === 'null') return `(${v} == null)`;
    if(r.t === '$type') return this.typeTest(v, r.tname, vt);
    const vu = unn(vt);
    if(vu === 'object' || vu === 'dynamic' || this.isTV(vu)) return `$eq(${v}, ${r.c})`;
    const c = this.convCost(r.t, vu, r) < Infinity ? this.cv(r, vu, e) : r.c;
    return `(${v} === ${c})`;
  },
  pat(p, v, vt){
    switch(p.k){
      case 'pconst': return this.patConst(p, v, vt);
      case 'pdisc': return 'true';
      case 'pvar': { const js = this.declare(p.n, vt, null, true); return `((${js} = ${v}), true)`; }
      case 'ptype': {
        const t = this.normT(p.t); let code = this.typeTest(v, t, vt);
        if(isNullable(vt) && unn(vt) === t) code = `(${v} != null)`;
        if(p.n){ const js = this.declare(p.n, t, null, true); code = `(${code} && ((${js} = ${v}), true))`; }
        return code;
      }
      case 'prel': { const r = this.ex(p.e, vt); const vu = this.under(unn(vt)); const c = this.convCost(r.t, vu, r) < Infinity ? this.cv(r, vu, p.e) : r.c; return `(${v} ${p.op} ${c})`; }
      case 'pand': return `(${this.pat(p.l, v, vt)} && ${this.pat(p.r, v, vt)})`;
      case 'por': return `(${this.pat(p.l, v, vt)} || ${this.pat(p.r, v, vt)})`;
      case 'pnot': return `!${this.pat(p.p, v, vt)}`;
      case 'ppos': { if(!isTup(unn(vt))) this.err('CS8130: Cannot infer the type of implicitly-typed deconstruction variable', p); const els = tupEls(unn(vt)); return '(' + p.items.map((q, i) => this.pat(q, `${v}[${i}]`, els[i].t)).join(' && ') + ')'; }
      case 'pprop': {
        const t = p.t ? this.normT(p.t) : unn(vt); const parts = [];
        if(p.t) parts.push(this.typeTest(v, t, vt)); else if(!isNullable(vt) && !this.isRefT(vt)) {} else parts.push(`(${v} != null)`);
        if(p.n){ const js = this.declare(p.n, t, null, true); parts.push(`((${js} = ${v}), true)`); }
        for(const pr of p.props){
          let cur = v, ct = t;
          for(const seg of pr.n.split('.')){ const r = this.instMem({c: cur, t: ct}, seg, p); cur = r.c; ct = r.t; }
          parts.push(this.pat(pr.p, cur, ct));
        }
        return '(' + (parts.join(' && ') || 'true') + ')';
      }
    }
    this.err('Unsupported pattern', p);
  },
  swEx(n, hint){
    const r = this.ex(n.x); const v = this.tmp(); this.pushScope();
    const arms = []; const types = [];
    for(const a of n.arms){
      this.pushScope(); let c = this.pat(a.p, v, r.t); if(a.w) c = `(${c} && ${this.cond(a.w)})`;
      const e = a.e.k === 'throw' ? {c: `$throwx(${a.e.e ? this.ex(a.e.e).c : ''})`, t: null} : this.ex(a.e.k === 'throwx' ? a.e : a.e, hint); this.popScope(); arms.push({c, e, node: a.e}); if(e.t) types.push(e.t);
    }
    this.popScope();
    let t = hint && types.every(x => this.convCost(x, hint) < Infinity) ? hint : null;
    if(!t){ const ts = types.filter(x => x !== 'null'); if(ts.every(x => x === ts[0])) t = ts[0]; else if(ts.every(x => isNumT(unn(x)))) t = ts.reduce((a, b) => this.promote(unn(a), unn(b))); else t = ts.find(a => ts.every(b => this.convCost(b, a) < Infinity)) || 'object'; if(types.includes('null') && !this.isRefT(t)) t += '?'; }
    let code = `$swfail(${v})`;
    for(let i = arms.length - 1; i >= 0; i--){ const a = arms[i]; code = `(${a.c} ? ${a.e.t === null ? a.e.c : this.cv(a.e, t, a.node)} : ${code})`; }
    return {c: `(${v} = ${r.c}, ${code})`, t: t || 'object'};
  },
  // ---- library calls ----
  outType(recvT, name, i, T){ if(/^Try(Dequeue|Pop|Peek|GetValue|Add)$/.test(name)){ const g = gp(unn(recvT)); if(g.n === 'Dictionary') return g.a[1]; if(g.n === 'PriorityQueue') return g.a[i]; return g.a[0] || 'object'; } if(name === 'TryParse') return recvT; return 'object'; },
  libArgs(args, hints, tvs, binds, recvT, name){
    return args.map((a, i) => {
      if(a.mod){ return this.refCode(a, this.outType(recvT, name, i)); }
      const h = hints[i]; const fin = t => { let s = t; for(const [k, v] of binds) s = subst(s, new Map([[k, v]])); return s; };
      if(a.defer){ const hh = h ? (() => { const m2 = new Map(); for(const tv of tvs) if(!binds.has(tv)) m2.set(tv, '$?'); return subst(fin(h), m2); })() : null; const r = this.ex(a.node, hh); if(h) unify(h, r.t, binds, tvs); return r.c; }
      if(h && isFn(h)) return a.r.c;
      return a.r.c;
    });
  },
  statCall(key, name, n, hint){
    key = KEYOF[key] || key; const e = SM[key] && SM[key][name];
    if(e === undefined) this.err(`CS0117: '${key}' does not contain a definition for '${name}'`, n);
    if(e === '$con') return this.consoleCall(name, n);
    const f = n.f; const T = f.targs ? f.targs.map(t => this.normT(t)) : [];
    if(key === 'Array' && e === '$arr'){ const a0 = this.ex(n.args[0].e); const et = isArr(a0.t) ? elemOf(a0.t) : 'object'; const rest = n.args.slice(1).map(a => ({e: a.e, name: a.name, line: a.line})); const fake = {k: 'call', line: n.line, f: {k: 'mem', o: n.args[0].e, n: name, line: n.line}, args: rest}; const nm = name === 'Reverse' || name === 'Sort' ? name : name; if(name === 'Sort' && !rest.length) return {c: `$A.Sort(${a0.c})`, t: 'void'}; return this.libCall({c: a0.c, t: 'List<' + et + '>'}, nm, fake, hint, false, true); }
    const args = this.mkArgs(n.args);
    const codes = args.map((a, i) => a.mod ? this.refCode(a, key === 'Enum' ? (T[0] || 'object') : (name === 'TryParse' ? (key === 'DateTime' ? 'DateTime' : key) : 'object')) : (a.defer ? this.ex(a.node).c : a.r.c));
    const call = (c, t) => ({c, t});
    const js = `$ST.${key}.${name}`;
    if(e === '$dbl') { const cs = args.map(a => this.numCv(a.r.c, unn(a.r.t), 'double')); return call(`${js}(${cs.join(', ')})`, 'double'); }
    if(e === '$flr'){ const t = unn(args[0].r.t) === 'decimal' ? 'decimal' : 'double'; const cs = args.map((a, i) => i === 0 ? this.numCv(a.r.c, unn(a.r.t), 'double') : a.r.c); return call(`${js}(${cs.join(', ')})`, t); }
    if(e === '$prom'){
      const ts = args.map(a => unn(a.r.t)).filter(t => isNumT(this.under(t)) || t === 'char'); if(!ts.length) this.err(`CS1503: Argument 1: cannot convert from '${args[0].r.t}' to 'double'`, n);
      const P = name === 'Abs' && args.length === 1 ? (ts[0] === 'char' ? 'int' : ts[0]) : ts.map(t => this.under(t)).reduce((a, b) => this.promote(a, b));
      const cs = args.map(a => this.numCv(a.r.c, unn(a.r.t), P)); return call(`${js}(${cs.join(', ')})`, name === 'CompareTo' || name === 'Sign' ? 'int' : P);
    }
    if(e === '$empty'){ const t = T[0] || 'object'; return call('[]', t + '[]'); }
    if(e === '$empty1'){ const t = T[0] || 'object'; return call('[]', `IEnumerable<${t}>`); }
    if(e === '$rep'){ return call(`${js}(${codes.join(', ')})`, `IEnumerable<${args[0].r.t}>`); }
    if(e === '$fromres' || e === '$tupc'){ if(e === '$tupc') return call(`[${codes.join(', ')}]`, '(' + args.map(a => a.r.t).join(',') + ')'); return call(codes[0], args[0].r.t); }
    if(e === '$task'){ return call(`${js}(${codes.join(', ')})`, name === 'Run' && args[0] && args[0].r && isFn(args[0].r.t) ? fnParts(args[0].r.t).r : 'void'); }
    if(e === '$inter') return call(`${js}(${codes.join(', ')})`, args[0] && args[0].lv ? args[0].refT : 'int');
    if(e === '$big'){ return call(`${js}(${codes.join(', ')})`, name === 'Log' ? 'double' : 'BigInteger'); }
    if(e === '$enum'){
      const typeArg = T[0] || (n.args[0] && n.args[0].e.k === 'typeof' ? this.normT(n.args[0].e.t) : null); if(!typeArg) this.err(`CS0411: The type arguments for method 'Enum.${name}' cannot be inferred from the usage`, n);
      const info = this.info(typeArg); if(!info || info.kind !== 'enum') this.err(`CS0246: '${typeArg}' is not an enum type`, n);
      const rest = n.args.filter(a => !(a.e.k === 'typeof')).map(a => a.mod ? this.refCode({node: a.e, decl: a.decl, discard: a.discard, mod: a.mod}, typeArg) : this.ex(a.e).c);
      const rt = name === 'Parse' || name === 'ToObject' ? typeArg : name === 'GetValues' ? typeArg + '[]' : name === 'GetNames' ? 'string[]' : name === 'GetName' ? 'string' : 'bool';
      return call(`$ST.Enum.${name}(${[info.js].concat(rest).join(', ')})`, rt);
    }
    if(e === '$arr') return call(`${js}(${codes.join(', ')})`, 'void');
    if(key === 'string' && name === 'Join'){
      const sep = codes[0]; let items;
      if(args.length === 2 && args[1].r && (isArr(args[1].r.t) || elemOfIter(args[1].r.t) && args[1].r.t !== 'string')) items = codes[1]; else items = `[${args.slice(1).map(a => this.toStr(a.r)).join(', ')}]`;
      return call(`$ST.string.Join(${sep}, ${items})`, 'string');
    }
    if(key === 'string' && (name === 'Format' || name === 'Concat')){
      if(name === 'Concat'){ if(args.length === 1 && args[0].r && elemOfIter(args[0].r.t) && args[0].r.t !== 'string') return call(`$ST.string.Join("", ${codes[0]})`, 'string'); return call(`(${args.map(a => this.toStr(a.r)).join(' + ') || '""'})`, 'string'); }
      if(args.length === 2 && args[1].r && isArr(args[1].r.t)) return call(`$fmt(${codes[0]}, ${codes[1]})`, 'string');
      return call(`$fmt(${codes[0]}, [${args.slice(1).map(a => this.isEnumT(unn(a.r.t)) ? this.toStr(a.r) : a.r.c).join(', ')}])`, 'string');
    }
    if(key === 'char' && args.length && args[0].r && unn(args[0].r.t) === 'int' && (name === 'ToString' || name === 'ConvertFromUtf32')) return call(`String.fromCodePoint(${codes[0]})`, 'string');
    if(key === 'Convert'){ const a0 = args[0] && args[0].r; if(a0 && unn(a0.t) === 'char' && /^To(Int|UInt|Byte|SByte|Double|Single|Decimal)/.test(name)) { return call(`$ST.Convert.${name}(${a0.c}.charCodeAt(0)${codes.slice(1).map(c => ', ' + c).join('')})`, e); } if(a0 && this.isEnumT(unn(a0.t)) && name === 'ToString') return call(this.toStr(a0), 'string'); }
    if(key === 'Math' && name === 'Round'){ return call(`${js}(${args.map((a, i) => i === 0 ? this.numCv(a.r.c, unn(a.r.t), 'double') : a.r.c).join(', ')})`, args[0] && unn(args[0].r.t) === 'decimal' ? 'decimal' : 'double'); }
    if(typeof e === 'string' && e[0] !== '$') return call(`${js}(${codes.join(', ')})`, e);
    this.err(`Unsupported library call ${key}.${name}`, n);
  },
  consoleCall(name, n){
    const args = n.args.map(a => this.ex(a.e)); const nl = name === 'WriteLine' ? ' + "\\n"' : '';
    if(!args.length) return {c: name === 'WriteLine' ? '$w("\\n")' : '$w("")', t: 'void'};
    if(args.length === 1){ const a = args[0]; if(unn(a.t) === 'char[]') return {c: `$w($ST.string.New(${a.c})${nl})`, t: 'void'}; if(a.t === 'void') this.err("CS1503: Argument 1: cannot convert from 'void' to 'object'", n); return {c: `$w(${this.toStr(a)}${nl})`, t: 'void'}; }
    if(unn(args[0].t) !== 'string') this.err(`CS1503: Argument 1: cannot convert from '${args[0].t}' to 'string'`, n);
    const rest = args.length === 2 && isArr(args[1].t) && args[1].t !== 'char[]' ? args[1].c : `[${args.slice(1).map(a => this.isEnumT(unn(a.t)) ? this.toStr(a) : a.c).join(', ')}]`;
    return {c: `$w($fmt(${args[0].c}, ${rest})${nl})`, t: 'void'};
  },
  libDesc(t, name){
    t = unn(t); const g = gp(t);
    if(t === 'string') return {d: LIB.string.m[name], tp: new Map(), mode: 'S'};
    if(isArr(t)){ const e = elemOf(t); const d = LIB.Array.m[name] !== undefined ? LIB.Array.m[name] : (LIB.List.m[name] !== undefined && ['Sort', 'Reverse', 'IndexOf', 'LastIndexOf', 'Find', 'FindAll', 'FindIndex', 'FindLast', 'FindLastIndex', 'Exists', 'TrueForAll', 'ForEach', 'ConvertAll', 'BinarySearch', 'CopyTo', 'Contains'].includes(name) && name !== 'Reverse' ? LIB.List.m[name] : undefined); return {d, tp: new Map([['T', e]]), mode: 'A', arr: true}; }
    const lib = LIB[g.n]; if(!lib) return {d: undefined, tp: new Map()};
    return {d: lib.m[name], tp: new Map((lib.tp || []).map((x, i) => [x, g.a[i] || 'object'])), mode: g.n === 'List' ? 'A' : 'O'};
  },
  libCall(r, name, n, hint, nc, viaStatic){
    const t = unn(r.t); const g = gp(t); const argNodes = n.args;
    if(name === 'Wait') return {c: 'undefined', t: 'void'}; if(name === 'GetAwaiter' || name === 'GetResult') return {c: r.c, t: r.t};
    // user extension methods
    const exts = this.ext.get(name);
    if(exts){
      const cands = exts.filter(m => { const pt = m.params[0].t; return this.convCost(r.t, pt, r) < Infinity || (m.tps && m.tps.length); }).map(m => ({m, map: new Map()}));
      if(cands.length){
        const argsAll = [{node: null, r: Object.assign({}, r), defer: false}].concat(this.mkArgs(argNodes));
        const sel = cands.map(c => ({c, s: this.scoreCall(c, argsAll)})).filter(x => x.s).sort((a, b) => a.s.total - b.s.total)[0];
        if(sel){ const bc = this.bindCall(sel.c, sel.s, argsAll, n.f.targs, n, hint); return {c: `${sel.c.m.cls.js}.${sel.c.m.js}(${bc.codes.join(', ')})`, t: bc.rt}; }
      }
    }
    const un_ = this.under(t);
    // value types / enums / any: ToString, Equals, CompareTo...
    const numeric = isNumT(un_) || t === 'char' || t === 'bool' || this.isEnumT(t);
    if(numeric){
      const args = this.mkArgs(argNodes).map(a => a.defer ? this.ex(a.node) : a.r);
      if(name === 'ToString'){ if(this.isEnumT(t) && !args.length) return {c: this.toStr(r), t: 'string'}; if(!args.length) return {c: this.toStr(r), t: 'string'}; return {c: `$fmtv(${r.c}, ${args[0].c})`, t: 'string'}; }
      if(name === 'Equals') return {c: `$eq(${r.c}, ${args[0].c})`, t: 'bool'};
      if(name === 'CompareTo') return {c: `$cmp(${r.c}, ${args[0].c})`, t: 'int'};
      if(name === 'GetHashCode') return {c: `$hash(${r.c})`, t: 'int'};
      if(name === 'GetType') return {c: `$typeof(${lq(t)}, null)`, t: 'Type'};
      if(name === 'HasFlag') return {c: `((${r.c} & ${args[0].c}) === ${args[0].c})`, t: 'bool'};
      if(name === 'ToUpper' || name === 'ToLower' || name === 'ToUpperInvariant' || name === 'ToLowerInvariant') return {c: `${r.c}.${name.includes('Upper') ? 'toUpperCase' : 'toLowerCase'}()`, t: 'char'};
      if(name === 'IsNaN') return {c: `Number.isNaN(${r.c})`, t: 'bool'};
      this.err(`CS1061: '${t}' does not contain a definition for '${name}'`, n);
    }
    // objects: user class instance universal methods
    if(this.info(t) || this.isTV(t) || t === 'object' || t === 'dynamic' || isFn(t) || this.isExc(t) || isTup(t)){
      if(name === 'GetType' && !n.args.length) return {c: `$gettype(${r.c})`, t: 'Type'};
      if(name === 'ToString' && !n.args.length) return {c: `$str(${r.c})`, t: 'string'};
      if(name === 'Equals' && n.args.length === 1) return {c: `$eq(${r.c}, ${this.ex(n.args[0].e).c})`, t: 'bool'};
      if(name === 'GetHashCode') return {c: `$hash(${r.c})`, t: 'int'};
      if(name === 'CompareTo' && n.args.length === 1) return {c: `$cmp(${r.c}, ${this.ex(n.args[0].e).c})`, t: 'int'};
      if(this.isTV(t) || t === 'dynamic'){ return {c: `${r.c}.${name}(${n.args.map(a => this.ex(a.e).c).join(', ')})`, t: 'dynamic'}; }
    }
    const args = this.mkArgs(argNodes);
    const {d, tp, mode, arr} = this.libDesc(t, name);
    let ret, hints = [];
    const tvs = new Set(['R', 'K', 'V', 'E', 'N', 'U']); const binds = new Map(tp);
    const elemT = elemOfIter(t);
    let jsFn;
    if(d !== undefined && !(g.n === 'List' && name === 'Reverse' && false)){
      if(Array.isArray(d)){ ret = d[0]; hints = d.slice(1); } else ret = d;
      jsFn = mode;
    } else if(elemT && this.linqHas(name)){
      const ld = LINQ[name]; ret = ld[0]; hints = ld.slice(1); binds.clear(); binds.set('T', elemT); jsFn = 'Q';
      if((name === 'Select' || name === 'Where') && argNodes[0] && argNodes[0].e.k === 'lambda' && argNodes[0].e.params.length === 2){ hints = [name === 'Select' ? 'Func<T,int,R>' : 'Func<T,int,bool>']; }
      if(name === 'GroupBy' && args.length >= 2 && argNodes[1].e.k === 'lambda'){ ret = 'IEnumerable<IGrouping<K,E>>'; }
      if(name === 'ToDictionary' && args.length < 2){ ret = 'Dictionary<K,T>'; }
      if(name === 'Cast' || name === 'OfType'){ binds.set('R', n.f.targs ? this.normT(n.f.targs[0]) : 'object'); }
    } else if(d === undefined){
      this.err(`CS1061: '${t}' does not contain a definition for '${name}' and no accessible extension method '${name}' accepting a first argument of type '${t}' could be found`, n);
    }
    if(ret === '$num' || ret === '$agg' || name === 'Zip' || name === 'Join'){
      return this.linqSpecial(r, name, args, binds, elemT, n);
    }
    // element-typed args get implicit conversion
    const elemArg = {Add: [0], Insert: [1], Contains: [0], Remove: [0], IndexOf: [0], LastIndexOf: [0], Push: [0], Enqueue: [0], AddFirst: [0], AddLast: [0], Append: [0], Prepend: [0], Fill: [0], Find: [], BinarySearch: [0]};
    const keyArg = {ContainsKey: [0], Remove: [0], TryGetValue: [0], TryAdd: [0, 1], Add: [0, 1], GetValueOrDefault: [0]};
    let argCodes = args.map((a, i) => {
      if(a.mod) return this.refCode(a, this.outType(t, name, i));
      const h = hints[i];
      if(a.defer){
        const m2 = new Map(); for(const tv of tvs) if(!binds.has(tv)) m2.set(tv, '$?');
        const hh = h ? subst(this.finBind(h, binds), m2) : null; const x = this.ex(a.node, hh); if(h) unify(h, x.t, binds, tvs); return x.c;
      }
      if(h && isFn(h)) return a.r.c;
      let want = null; const gg = gp(t);
      if((g.n === 'Dictionary' || g.n === 'SortedDictionary' || g.n === 'SortedList') && keyArg[name] && keyArg[name].includes(i)) want = gg.a[name === 'Add' || name === 'TryAdd' ? i : 0];
      else if(g.n === 'PriorityQueue' && name === 'Enqueue') want = gg.a[i];
      else if(elemArg[name] && elemArg[name].includes(i) && (tp.get('T'))) want = tp.get('T');
      if(want && !this.isTV(want) && this.convCost(a.r.t, want, a.r) < Infinity) return this.cv(a.r, want, a.node);
      return a.r.c;
    });
    let rt = this.finBind(ret, binds); { const m3 = new Map(); for(const tv of tvs) if(new RegExp('\\b' + tv + '\\b').test(rt) && !binds.has(tv)) m3.set(tv, 'object'); if(m3.size) rt = subst(rt, m3); }
    if(name === 'Sort' && g.n !== 'List' && !isArr(t) && false) {}
    if(jsFn === 'O' && /^Try(GetValue|Dequeue|Pop|Peek)$/.test(name)){ const gg = gp(t); const ds = g.n === 'Dictionary' || g.n === 'SortedDictionary' || g.n === 'SortedList' ? [gg.a[1]] : g.n === 'PriorityQueue' ? [gg.a[0], gg.a[1]] : [gg.a[0]]; argCodes = argCodes.concat(ds.map(x => this.defv(x || 'object'))); }
    const oc = r.c;
    let code;
    if(jsFn === 'S') code = `$S.${name}(${[oc].concat(argCodes).join(', ')})`;
    else if(jsFn === 'A') code = `$A.${name}(${[oc].concat(argCodes).join(', ')})`;
    else if(jsFn === 'Q') code = `$Q.${name}(${[oc].concat(argCodes).join(', ')})`;
    else code = `${oc}${nc ? '?.' : '.'}${name}(${argCodes.join(', ')})`;
    if(/^(FirstOrDefault|LastOrDefault|SingleOrDefault|ElementAtOrDefault|GetValueOrDefault)$/.test(name) && !this.isRefT(rt) && !(name === 'GetValueOrDefault' && argCodes.length > 1) && !(jsFn === 'Q' && argCodes.length && false)){ code = `$dflt(${code}, ${this.defv(rt)})`; }
    if(name === 'Count' && jsFn === 'Q' && argCodes.length === 0 && (isArr(t) || g.n === 'List')) code = `${oc}.length`;
    if(nc && jsFn !== 'O') code = `(${oc} == null ? null : ${code})`;
    if(nc && !this.isRefT(rt) && rt !== 'void') rt += '?';
    if(g.n === 'KeyValuePair' && name === 'ToString') code = `$str(${oc})`;
    return {c: code, t: rt};
  },
  finBind(t, binds){ let s = t; for(const [k, v] of binds) s = subst(s, new Map([[k, v]])); return s; },
  linqSpecial(r, name, args, binds, T, n){
    const oc = r.c; const lamArg = (i, ret) => { const a = args[i]; if(!a) return null; const h = a.defer ? mkFn([T], ret || '$?') : null; return a.defer ? this.ex(a.node, h) : a.r; };
    if(name === 'Sum' || name === 'Min' || name === 'Max' || name === 'Average'){
      let sel = null, t = T;
      if(args.length && args[0].defer){ sel = this.ex(args[0].node, mkFn([T], '$?')); t = fnParts(sel.t).r; }
      else if(args.length && args[0].r && isFn(args[0].r.t)){ sel = args[0].r; t = fnParts(sel.t).r; }
      const u = this.under(unn(t)); const rt = name === 'Average' ? (u === 'decimal' ? 'decimal' : 'double') : ((name === 'Sum') && (u === 'int' || u === 'long' || u === 'double' || u === 'decimal' || u === 'float' || u === 'uint' || u === 'ulong')) ? t : t;
      const isBig = BIGS.has(u), isF = FLTS.has(u);
      return {c: `$Q.${name}(${oc}${sel ? ', ' + sel.c : ''}${isBig ? ', true' : ''})`, t: rt};
    }
    if(name === 'Aggregate'){
      if(args.length === 1){ const f = this.ex(args[0].node, mkFn([T, T], T)); return {c: `$Q.Aggregate(${oc}, undefined, ${f.c}, true)`, t: T}; }
      const seed = args[0].defer ? this.ex(args[0].node) : args[0].r; const st = seed.t === 'null' ? 'object' : seed.t;
      const f = this.ex(args[1].node, mkFn([st, T], st)); const res = args[2] ? this.ex(args[2].node, mkFn([st], '$?')) : null;
      const ft = res ? fnParts(res.t).r : st;
      return {c: `$Q.Aggregate(${oc}, ${seed.c}, ${f.c}${res ? ', false, ' + res.c : ''})`, t: ft};
    }
    if(name === 'Zip'){
      const o = args[0].r; const U = elemOfIter(o.t) || 'object';
      if(args[1]){ const f = this.ex(args[1].node, mkFn([T, U], '$?')); return {c: `$Q.Zip(${oc}, ${o.c}, ${f.c})`, t: `IEnumerable<${fnParts(f.t).r}>`}; }
      return {c: `$Q.Zip(${oc}, ${o.c})`, t: `IEnumerable<(${T},${U})>`};
    }
    if(name === 'Join'){
      const inner = args[0].r; const U = elemOfIter(inner.t) || 'object';
      const ok = this.ex(args[1].node, mkFn([T], '$?')), ik = this.ex(args[2].node, mkFn([U], '$?')); const res = this.ex(args[3].node, mkFn([T, U], '$?'));
      return {c: `$Q.Join(${oc}, ${inner.c}, ${ok.c}, ${ik.c}, ${res.c})`, t: `IEnumerable<${fnParts(res.t).r}>`};
    }
  }
});
// ===== runtime =====
class NeedInput {}
class ExitSignal { constructor(code){ this.code = code; } }
class Fault { constructor(m, c){ this.message = m; this.code = c; this.fault = true; } }
function createRuntime(o){
  const stdinText = o.stdin || '', eofFlag = !!o.eof, timeoutMs = o.timeoutMs || 0;
  let deadline = Date.now() + timeoutMs, suppress = false, inPos = 0;
  const chunks = []; let outTotal = 0, pend = [], lastFlush = 0, dropped = false;
  const MAX_OUT = o.maxOutput || 400 * 1024;
  const toBytes = s => /^[\x00-\x7f]*$/.test(s) ? s : unescape(encodeURIComponent(s));
  function write(stream, s){
    if(suppress || !s) return;
    s = toBytes(s); let over = false;
    if(outTotal + s.length > MAX_OUT){ s = s.slice(0, Math.max(0, MAX_OUT - outTotal)); over = true; }
    outTotal += s.length;
    if(!dropped){ const last = chunks[chunks.length - 1]; if(last && last.s === stream) last.t += s; else chunks.push({s: stream, t: s}); if(o.onOutput && outTotal > 2e6){ dropped = true; chunks.length = 0; } }
    if(o.onOutput){ const pl = pend[pend.length - 1]; if(pl && pl.s === stream) pl.t += s; else pend.push({s: stream, t: s}); const now = Date.now(); if(now - lastFlush > 50){ lastFlush = now; o.onOutput(pend); pend = []; } }
    if(over){ if(o.onOutput && pend.length){ o.onOutput(pend); pend = []; } throw new Fault('Output limit reached (400 KB). The program was stopped.', 1); }
  }
  const L = {};
  L.$w = s => write(1, s); L.$we = s => write(2, s);
  // ---------- base object ----------
  let hid = 0;
  class $Obj { ToString(){ return this.constructor.$n || 'Object'; } Equals(x){ return this === x; } GetHashCode(){ return this.$h || (this.$h = ++hid * 2654435 | 0); } GetType(){ return $typeof(this.constructor.$n || 'Object', this.constructor); } }
  L.$Obj = $Obj;
  class $Type { constructor(n, f, c){ this.Name = n; this.FullName = f; this.$c = c; } ToString(){ return this.FullName; } GetHashCode(){ return $hash(this.FullName); } Equals(x){ return x instanceof $Type && x.FullName === this.FullName; } }
  const PN = {int: 'Int32', long: 'Int64', short: 'Int16', byte: 'Byte', sbyte: 'SByte', uint: 'UInt32', ulong: 'UInt64', ushort: 'UInt16', double: 'Double', float: 'Single', decimal: 'Decimal', bool: 'Boolean', char: 'Char', string: 'String', object: 'Object'};
  const $typeof = (t, c) => { const b = t.replace(/\?$/, ''); if(PN[b]) return new $Type(PN[b], 'System.' + PN[b]); const m = /^([A-Za-z_]\w*)</.exec(b); if(m) return new $Type(m[1] + '`1', 'System.Collections.Generic.' + m[1] + '`1[' + b.slice(m[1].length + 1, -1) + ']'); if(c && c.$full) return new $Type(c.$n, c.$full); return new $Type(b, b, c); };
  L.$typeof = $typeof;
  L.$gettype = v => { if(v == null) throw mkEx('NullReferenceException'); if(typeof v === 'string') return $typeof('string'); if(typeof v === 'number') return $typeof(Number.isInteger(v) ? 'int' : 'double'); if(typeof v === 'bigint') return $typeof('long'); if(typeof v === 'boolean') return $typeof('bool'); if(Array.isArray(v)) return new $Type('Object[]', 'System.Object[]'); return v.GetType(); };
  // ---------- exceptions ----------
  const EXCT = {};
  class Exception extends $Obj {
    constructor(...a){ super(); if(a.length) this.$init(...a); }
    $init(m, i){ if(m instanceof Exception){ i = m; m = undefined; } this.$m = m; this.InnerException = i || null; }
    $cException_0(){ return this; } $cException_1(m){ this.$init(m); return this; } $cException_2(m, i){ this.$init(m, i); return this; }
    get Message(){ return this.$m != null ? this.$m : `Exception of type '${this.constructor.$full || this.constructor.$n}' was thrown.`; } set Message(v){ this.$m = v; }
    get StackTrace(){ return null; } get Source(){ return 'Program'; } get HResult(){ return -2146233088; } get Data(){ return this.$d || (this.$d = new $Dict()); }
    GetBaseException(){ let e = this; while(e.InnerException) e = e.InnerException; return e; }
    ToString(){ return (this.constructor.$full || this.constructor.$n) + ': ' + this.Message + (this.InnerException ? ' ---> ' + this.InnerException.ToString() : ''); }
  }
  Exception.$n = 'Exception'; Exception.$full = 'System.Exception'; Exception.$ifs = new Set(); EXCT.Exception = Exception; L.Exception = Exception;
  const EXN = typeof EXC !== 'undefined' ? EXC : {};
  const NSX = {KeyNotFoundException: 'System.Collections.Generic.', IOException: 'System.IO.', FileNotFoundException: 'System.IO.', DirectoryNotFoundException: 'System.IO.', EndOfStreamException: 'System.IO.', SwitchExpressionException: 'System.Runtime.CompilerServices.'};
  EXN.SwitchExpressionException = 'InvalidOperationException';
  const mk = n => { if(EXCT[n]) return EXCT[n]; const P = mk(EXN[n] || 'Exception'); const C = {[n]: class extends P {}}[n]; C.$n = n; C.$full = (NSX[n] || 'System.') + n; EXCT[n] = C; L[n] = C; return C; };
  for(const n in EXN) if(n !== 'Exception') mk(n);
  const pm = (p, m) => m + ' (Parameter \'' + p + '\')';
  EXCT.ArgumentException.prototype.$init = function(m, p){ if(m instanceof Exception) return Exception.prototype.$init.call(this, m, p); this.$m = m == null ? 'Value does not fall within the expected range.' : p && typeof p === 'string' ? pm(p, m) : m; this.InnerException = p instanceof Exception ? p : null; };
  EXCT.ArgumentNullException.prototype.$init = function(p, m){ this.$m = m ? pm(p, m) : p ? pm(p, 'Value cannot be null.') : 'Value cannot be null.'; };
  EXCT.ArgumentOutOfRangeException.prototype.$init = function(p, m){ this.$m = m ? pm(p, m) : p ? pm(p, 'Specified argument was out of the range of valid values.') : 'Specified argument was out of the range of valid values.'; };
  const mkEx = (n, m) => { const e = new EXCT[n](); if(m !== undefined) e.$m = m; return e; };
  L.$mkEx = mkEx;
  L.$exw = e => {
    if(e instanceof Exception) return e;
    if(e instanceof NeedInput || e instanceof ExitSignal || e instanceof Fault) throw e;
    if(e instanceof RangeError){ if(/call stack/i.test(e.message)) throw e; return mkEx('OutOfMemoryException', 'Array dimensions exceeded supported range.'); }
    if(e instanceof TypeError) return mkEx('NullReferenceException', 'Object reference not set to an instance of an object.');
    if(e instanceof Error) return mkEx('Exception', e.message);
    return e;
  };
  L.$throwx = e => { if(e == null) throw mkEx('NullReferenceException', 'Object reference not set to an instance of an object.'); throw e; };
  L.$swfail = v => { throw mkEx('SwitchExpressionException', 'Non-exhaustive switch expression failed to match its input.'); };
  L.$dispose = x => { if(x != null && x.Dispose) x.Dispose(); };
  // ---------- numbers ----------
  const DBZ = () => mkEx('DivideByZeroException', 'Attempted to divide by zero.');
  L.$idiv = (a, b) => { if(b === 0) throw DBZ(); return (a / b) | 0; };
  L.$imod = (a, b) => { if(b === 0) throw DBZ(); return a % b | 0; };
  L.$udiv = (a, b) => { if(b === 0) throw DBZ(); return Math.floor(a / b) >>> 0; };
  L.$umod = (a, b) => { if(b === 0) throw DBZ(); return (a % b) >>> 0; };
  L.$ldiv = (a, b) => { if(b === 0n) throw DBZ(); return BigInt.asIntN(64, a / b); };
  L.$lmod = (a, b) => { if(b === 0n) throw DBZ(); return a % b; };
  L.$dm = x => typeof x === 'number' && isFinite(x) ? +x.toPrecision(15) : x;
  L.$d2i = x => x !== x ? -2147483648 : x >= 2147483647 ? 2147483647 : x <= -2147483648 ? -2147483648 : Math.trunc(x);
  L.$d2ui = x => x !== x || x <= 0 ? 0 : x >= 4294967295 ? 4294967295 : Math.trunc(x);
  L.$d2l = x => x !== x ? -9223372036854775808n : x >= 9223372036854775807 ? 9223372036854775807n : x <= -9223372036854775808 ? -9223372036854775808n : BigInt(Math.trunc(x));
  L.$d2ul = x => x !== x || x <= 0 ? 0n : x >= 18446744073709551615 ? 18446744073709551615n : BigInt(Math.trunc(x));
  L.$nn = (v, f) => v == null ? null : f(v);
  L.$nv = v => { if(v == null) throw mkEx('InvalidOperationException', 'Nullable object must have a value.'); return v; };
  L.$dflt = (v, d) => v === undefined ? d : v;
  let kk = 0; const chk = () => { if(timeoutMs && Date.now() > deadline) throw new Fault('Time limit exceeded (' + Math.round(timeoutMs / 1000) + ' seconds). The program was stopped.', 1); };
  L.$tick = () => { if(!(++kk & 1048575)) chk(); };
  // ---------- ref / misc ----------
  L.$R = (g, s) => ({get v(){ return g(); }, set v(x){ s(x); }});
  class $Anon extends $Obj { ToString(){ return '{ ' + Object.keys(this).map(k => k + ' = ' + str(this[k])).join(', ') + ' }'; } Equals(x){ return x instanceof $Anon && Object.keys(this).every(k => $eq(this[k], x[k])); } GetHashCode(){ return hashAll(Object.keys(this).map(k => this[k])); } }
  L.$anon = ob => Object.assign(new $Anon(), ob);
  const NF = n => n === 'int' ? 'Int32' : PN[n] || n;
  const tn = v => v === null ? 'null' : typeof v === 'string' ? 'System.String' : typeof v === 'number' ? (Number.isInteger(v) ? 'System.Int32' : 'System.Double') : typeof v === 'bigint' ? 'System.Int64' : typeof v === 'boolean' ? 'System.Boolean' : v.constructor && (v.constructor.$full || v.constructor.$n) || 'System.Object';
  L.$unbox = (v, t) => {
    if(v == null) throw mkEx('NullReferenceException', 'Object reference not set to an instance of an object.');
    const ok = t === 'string' ? typeof v === 'string' : t === 'char' ? typeof v === 'string' : t === 'bool' ? typeof v === 'boolean' : (t === 'long' || t === 'ulong') ? typeof v === 'bigint' : typeof v === 'number';
    if(!ok) throw mkEx('InvalidCastException', `Unable to cast object of type '${tn(v)}' to type 'System.${NF(t)}'.`);
    return v;
  };
  L.$cast = (v, C) => { if(v == null || v instanceof C) return v; throw mkEx('InvalidCastException', `Unable to cast object of type '${tn(v)}' to type '${C.$full || C.$n}'.`); };
  const BI = {IEnumerable: v => Array.isArray(v) || typeof v === 'string' || (v && (v.$arr || v[Symbol.iterator])), IList: Array.isArray, ICollection: v => Array.isArray(v) || (v && v.$arr), IComparable: v => typeof v !== 'object' || (v && v.CompareTo), IDisposable: v => v && v.Dispose, IEquatable: v => v != null, IFormattable: v => typeof v === 'number', IDictionary: v => v instanceof $Dict, ICloneable: v => Array.isArray(v) || typeof v === 'string'};
  const isI = (v, n) => { if(v == null) return false; const c = v.constructor; if(c && c.$ifs){ const ci = (cl) => { while(cl && cl !== Object){ if(cl.$ifs && cl.$ifs.has(n)) return true; cl = Object.getPrototypeOf(cl); } return false; }; if(ci(c)) return true; } return !!(BI[n] && BI[n](v)); };
  L.$isI = isI;
  L.$castI = (v, n) => { if(v == null || isI(v, n)) return v; throw mkEx('InvalidCastException', `Unable to cast object of type '${tn(v)}' to type '${n}'.`); };
  L.$enum = (name, items, flags) => {
    const E = Object.assign({$name: name, $items: items, $flags: !!flags}, items);
    E.$n = v => { for(const k in items) if(items[k] === v) return k; if(flags && v){ const ps = []; let r = v; for(const k in items){ const iv = items[k]; if(iv && (r & iv) === iv){ ps.push(k); r &= ~iv; } } if(ps.length && !r) return ps.reverse().join(', '); } return String(v); };
    return E;
  };
  // ---------- equality / hash / compare / string conversion ----------
  const coll = new Intl.Collator('en');
  const cmp = (a, b) => {
    if(a === b) return 0; if(a == null) return -1; if(b == null) return 1;
    if(typeof a === 'string') return typeof b === 'string' ? Math.sign(coll.compare(a, b)) || (a < b ? -1 : a > b ? 1 : 0) : 0;
    if(typeof a === 'number' || typeof a === 'bigint' || typeof a === 'boolean') return a < b ? -1 : a > b ? 1 : 0;
    if(Array.isArray(a)){ for(let i = 0; i < a.length; i++){ const c = cmp(a[i], b[i]); if(c) return c; } return 0; }
    if(a.CompareTo) return a.CompareTo(b);
    throw mkEx('InvalidOperationException', 'Failed to compare two elements in the array.');
  };
  L.$cmp = cmp;
  const ocmp = (a, b) => a < b ? -1 : a > b ? 1 : 0;
  const eq = (a, b) => { if(a === b) return true; if(a == null || b == null) return false; if(typeof a !== 'object') return typeof a === 'number' && a !== a && b !== b; if(Array.isArray(a)) return Array.isArray(b) && a.length === b.length && a.every((x, i) => eq(x, b[i])); return !!a.Equals(b); };
  L.$eq = eq;
  const strHash = s => { let h = 5381; for(let i = 0; i < s.length; i++) h = (h * 33 + s.charCodeAt(i)) | 0; return h; };
  const hash = v => { if(v == null) return 0; if(typeof v === 'string') return strHash(v); if(typeof v === 'number') return Number.isInteger(v) && Math.abs(v) < 2147483648 ? v | 0 : strHash(String(v)); if(typeof v === 'bigint') return Number(BigInt.asIntN(32, v ^ (v >> 32n))); if(typeof v === 'boolean') return v ? 1 : 0; if(Array.isArray(v)) return hashAll(v); return v.GetHashCode(); };
  const hashAll = a => { let h = 17; for(const x of a) h = (Math.imul(h, 31) + hash(x)) | 0; return h; };
  L.$hash = hash; L.$hashAll = hashAll;
  const dstr = x => {
    if(x !== x) return 'NaN'; if(x === Infinity) return 'Infinity'; if(x === -Infinity) return '-Infinity'; if(x === 0) return Object.is(x, -0) ? '-0' : '0';
    let ex = x.toExponential(), [m, e] = ex.split('e'); let digs = m.replace('-', '').replace('.', '');
    if(digs.length > 9 && Math.fround(x) === x){ for(let p = 1; p <= 9; p++){ const s = x.toExponential(p - 1); if(Math.fround(+s) === x){ [m, e] = s.split('e'); digs = m.replace('-', '').replace('.', ''); break; } } }
    digs = digs.replace(/0+$/, '') || '0'; const E = +e, neg = x < 0 ? '-' : '';
    if(E >= 15 || E < -5){ return neg + digs[0] + (digs.length > 1 ? '.' + digs.slice(1) : '') + 'E' + (E < 0 ? '-' : '+') + String(Math.abs(E)).padStart(2, '0'); }
    if(E < 0) return neg + '0.' + '0'.repeat(-E - 1) + digs;
    if(digs.length <= E + 1) return neg + digs + '0'.repeat(E + 1 - digs.length);
    return neg + digs.slice(0, E + 1) + '.' + digs.slice(E + 1);
  };
  L.$dstr = dstr;
  const str = v => {
    if(v == null) return ''; if(typeof v === 'string') return v; if(typeof v === 'number') return Number.isInteger(v) ? String(v) : dstr(v); if(typeof v === 'bigint') return String(v);
    if(typeof v === 'boolean') return v ? 'True' : 'False';
    if(Array.isArray(v)) return '(' + v.map(str).join(', ') + ')';
    if(typeof v === 'function') return 'System.Func';
    return v.ToString();
  };
  L.$str = str; L.$ss = s => s == null ? '' : s;
  // ---------- formatting ----------
  const group = s => s.replace(/\B(?=(\d{3})+(?!\d))/g, ',');
  const fixed = (x, p) => { if(Math.abs(x) >= 1e21) return BigInt(Math.round(x)).toString() + (p ? '.' + '0'.repeat(p) : ''); return x.toFixed(Math.min(p, 100)); };
  function expo(x, p, ch, minDig){ let s = x.toExponential(p); let [m, e] = s.split('e'); const sg = e[0] === '-' ? '-' : '+'; e = e.replace(/^[+-]/, '').padStart(minDig, '0'); return m + ch + sg + e; }
  function custom(x, f){
    const secs = f.split(';'); let sec = secs[0];
    if(x < 0 && secs.length > 1){ sec = secs[1]; x = -x; } else if(x === 0 && secs.length > 2) sec = secs[2];
    let neg = x < 0 || Object.is(x, -0) && false; if(neg) x = -x;
    let pct = 0; for(const c of sec) if(c === '%') pct++; x = x * Math.pow(100, pct / 1 === 0 ? 0 : 1) ; if(!pct) x = Math.abs(x);
    // tokenise
    let i = 0, pre = '', intP = '', decP = '', post = '', seenDot = false, seenDig = false, comma = false, scale = 0, trailC = 0, expo_ = null; const lit = [];
    const toks = [];
    while(i < sec.length){ const c = sec[i];
      if(c === "'" || c === '"'){ const j = sec.indexOf(c, i + 1); toks.push({l: sec.slice(i + 1, j < 0 ? sec.length : j)}); i = j < 0 ? sec.length : j + 1; continue; }
      if(c === '\\'){ toks.push({l: sec[i + 1] || ''}); i += 2; continue; }
      if((c === 'E' || c === 'e') && /^[Ee][+-]?0+/.test(sec.slice(i))){ const m = /^[Ee]([+-]?)(0+)/.exec(sec.slice(i)); expo_ = {ch: c, plus: m[1], n: m[2].length}; toks.push({e: 1}); i += m[0].length; continue; }
      toks.push(c === '0' || c === '#' || c === '.' || c === ',' ? {d: c} : {l: c}); i++; }
    // locate digit region
    let first = toks.findIndex(t => t.d === '0' || t.d === '#' || t.d === '.'), last = -1; toks.forEach((t, k) => { if(t.d === '0' || t.d === '#' || t.d === '.') last = k; });
    if(first < 0){ return toks.map(t => t.l || '').join('') ; }
    const head = toks.slice(0, first).map(t => t.l !== undefined ? t.l : t.d === ',' ? '' : '').join(''), core = toks.slice(first, last + 1), tail = toks.slice(last + 1);
    const tailS = tail.map(t => t.e ? '\u0001' : t.l !== undefined ? t.l : '').join('');
    const dotAt = core.findIndex(t => t.d === '.'); const ip = dotAt < 0 ? core : core.slice(0, dotAt), dp = dotAt < 0 ? [] : core.slice(dotAt + 1);
    let grp = false, sc = 0; { const ds = ip.filter(t => t.d !== undefined); let lastDig = -1; ds.forEach((t, k) => { if(t.d !== ',') lastDig = k; }); ds.forEach((t, k) => { if(t.d === ','){ if(k > lastDig) sc++; else grp = true; } }); }
    x = x / Math.pow(1000, sc); const ipd = ip.filter(t => t.d === '0' || t.d === '#'), dpd = dp.filter(t => t.d === '0' || t.d === '#');
    let ex = 0; if(expo_ && x !== 0){ ex = Math.floor(Math.log10(x)) - (ipd.length - 1); x = x / Math.pow(10, ex); if(+x.toFixed(dpd.length) >= Math.pow(10, ipd.length)){ x /= 10; ex++; } }
    let s = fixed(x, dpd.length); let [is, ds] = s.split('.'); ds = ds || '';
    let minI = ipd.filter(t => t.d === '0').length; is = is.replace(/^0+/, ''); is = is.padStart(minI, '0');
    let dd = ds.split(''); while(dd.length && dpd[dd.length - 1] && dpd[dd.length - 1].d === '#' && dd[dd.length - 1] === '0') dd.pop();
    // place integer digits into ip pattern (extra digits go leftmost)
    let out = '', k = is.length, nd = ipd.length; let digitsLeft = is.length; let pos = 0;
    const ipOut = []; let di = 0; const ipDigits = is.split(''); let extra = Math.max(0, ipDigits.length - nd);
    let intStr = ''; for(let q = 0; q < ip.length; q++){ const t = ip[q]; if(t.d === '0' || t.d === '#'){ if(di === 0 && extra > 0){ intStr += ipDigits.slice(0, extra + 1).join(''); di = extra + 1; } else { const idx = di; di++; const rem = nd - (ipd.indexOf(t)); intStr += ''; } } }
    // simpler: digits right-aligned, with '#' positions dropped when no digit
    const total = Math.max(ipDigits.length, 0); let digs = ipDigits.slice(); let res = []; let remaining = digs.length;
    for(let q = ipd.length - 1, di2 = digs.length - 1; q >= 0 || di2 >= 0; q--, di2--){ if(di2 >= 0) res.unshift(digs[di2]); else if(ipd[q] && ipd[q].d === '0') res.unshift('0'); }
    let ints = res.join(''); if(grp) ints = group(ints);
    let body = ints + (dd.length || (dp.length && dp.some(t => t.d === '0')) ? (dd.length ? '.' + dd.join('') : '') : '');
    if(dp.length && !dd.length && dpd.some(t => t.d === '0')) body = ints;
    // literals inside the core are rare; ignore
    let r = head + body + tailS;
    if(expo_){ r = r.replace('\u0001', expo_.ch + (ex < 0 ? '-' : expo_.plus === '+' ? '+' : '') + String(Math.abs(ex)).padStart(expo_.n, '0')); }
    if(pct) r = r.replace(/%/g, '') + ''.padEnd(0), r = head + body + tailS.replace(/%/g, '') + '%'.repeat(pct);
    const isZero = !/[1-9]/.test(body);
    return (x0neg(neg, isZero)) + r;
  }
  const x0neg = (n, z) => n && !z ? '-' : '';
  function fmtv(v, f){
    if(v == null) return '';
    if(f === undefined || f === '' || f === null) return str(v);
    if(typeof v === 'string') return v;
    if(typeof v === 'boolean') return v ? 'True' : 'False';
    if(typeof v === 'number' || typeof v === 'bigint'){
      const big = typeof v === 'bigint'; const m = /^([A-Za-z])(\d{0,2})$/.exec(f);
      if(m){
        const c = m[1], uc = c.toUpperCase(); const has = m[2] !== ''; const p = has ? +m[2] : null; const x = big ? v : v; const nx = Number(v); const neg = nx < 0 || Object.is(nx, -0) && false;
        const sgn = neg ? '-' : ''; const ax = big ? (v < 0n ? -v : v) : Math.abs(nx);
        if(!big && !isFinite(nx)) return dstr(nx);
        switch(uc){
          case 'F': return sgn + fixed(Number(ax), p === null ? 2 : p) .replace(/^-/, '') + '' ;
          case 'N': { const s = fixed(Number(ax), p === null ? 2 : p); const [a, b] = s.split('.'); return sgn + group(a) + (b ? '.' + b : ''); }
          case 'D': { let s = String(ax); if(p !== null) s = s.padStart(p, '0'); return sgn + s; }
          case 'X': { let s = (big ? BigInt.asUintN(64, v) : (nx < 0 ? nx >>> 0 : nx)).toString(16); if(p !== null) s = s.padStart(p, '0'); return c === 'x' ? s : s.toUpperCase(); }
          case 'B': { let s = (big ? BigInt.asUintN(64, v) : (nx < 0 ? nx >>> 0 : nx)).toString(2); if(p !== null) s = s.padStart(p, '0'); return s; }
          case 'E': return (neg ? '-' : '') + expo(Number(ax), p === null ? 6 : p, c, 3);
          case 'P': { const s = fixed(Number(ax) * 100, p === null ? 2 : p); const [a, b] = s.split('.'); return sgn + group(a) + (b ? '.' + b : '') + '%'; }
          case 'C': { const s = fixed(Number(ax), p === null ? 2 : p); const [a, b] = s.split('.'); return (neg ? '-' : '') + '$' + group(a) + (b ? '.' + b : ''); }
          case 'G': case 'R': { if(big || Number.isInteger(nx) && p === null) return String(v); if(p === null) return dstr(nx); let s = nx.toPrecision(p || 15); if(s.includes('e')){ s = expo(nx, (p || 15) - 1, 'E', 2).replace(/\.?0+E/, 'E'); } else if(s.includes('.')) s = s.replace(/0+$/, '').replace(/\.$/, ''); return s; }
        }
      }
      return custom(Number(v), f);
    }
    if(v.ToString && v.ToString.length >= 0 && typeof v.ToStringF === 'function') return v.ToStringF(f);
    return str(v);
  }
  L.$fmtv = fmtv;
  L.$pad = (s, a) => a < 0 ? s.padEnd(-a) : s.padStart(a);
  const fmt = (f, args) => {
    if(f == null) throw mkEx('ArgumentNullException', "Value cannot be null. (Parameter 'format')");
    let out = '', i = 0;
    while(i < f.length){
      const c = f[i];
      if(c === '{'){ if(f[i + 1] === '{'){ out += '{'; i += 2; continue; } const j = f.indexOf('}', i); const m = j < 0 ? null : /^(\d+)(?:,(-?\d+))?(?::(.*))?$/s.exec(f.slice(i + 1, j)); if(!m) throw mkEx('FormatException', 'Input string was not in a correct format.'); const idx = +m[1]; if(idx >= args.length) throw mkEx('FormatException', 'Index (zero based) must be greater than or equal to zero and less than the size of the argument list.'); let s = fmtv(args[idx], m[3]); if(m[2]) s = +m[2] < 0 ? s.padEnd(-m[2]) : s.padStart(+m[2]); out += s; i = j + 1; continue; }
      if(c === '}'){ if(f[i + 1] === '}'){ out += '}'; i += 2; continue; } throw mkEx('FormatException', 'Input string was not in a correct format.'); }
      out += c; i++;
    }
    return out;
  };
  L.$fmt = fmt;
  // ---------- arrays / lists ----------
  const oob = () => mkEx('IndexOutOfRangeException', 'Index was outside the bounds of the array.');
  L.$ai = (a, i) => { if(i < 0 || i >= a.length) throw oob(); return a[i]; };
  L.$ast = (a, i, v) => { if(i < 0 || i >= a.length) throw oob(); return a[i] = v; };
  const lerr = () => mkEx('ArgumentOutOfRangeException', "Index was out of range. Must be non-negative and less than the size of the collection. (Parameter 'index')");
  L.$li = (a, i) => { if(i < 0 || i >= a.length) throw lerr(); return a[i]; };
  L.$lst = (a, i, v) => { if(i < 0 || i >= a.length) throw lerr(); return a[i] = v; };
  L.$sat = (s, i) => { if(i < 0 || i >= s.length) throw mkEx('IndexOutOfRangeException', 'Index was outside the bounds of the array.'); return s[i]; };
  L.$len = a => { let n = 1; while(Array.isArray(a)){ n *= a.length; a = a[0]; if(n === 0) break; } return n; };
  L.$arr = function(a, b){ if(arguments.length < 2) return Array.from(it(a)); if(a < 0) throw mkEx('OverflowException', 'Arithmetic operation resulted in an overflow.'); return new Array(a).fill(b); };
  L.$arrf = (n, mkf) => { if(n < 0) throw mkEx('OverflowException', 'Arithmetic operation resulted in an overflow.'); const r = new Array(n); for(let i = 0; i < n; i++) r[i] = mkf(); return r; };
  L.$arrN = (dims, mkf) => { const rec = d => { if(dims[d] < 0) throw mkEx('OverflowException', 'Arithmetic operation resulted in an overflow.'); const r = new Array(dims[d]); for(let i = 0; i < dims[d]; i++) r[i] = d === dims.length - 1 ? mkf() : rec(d + 1); return r; }; return rec(0); };
  L.$flat = a => { const r = []; const rec = x => { for(const y of x) Array.isArray(y) ? rec(y) : r.push(y); }; rec(a); return r; };
  L.$hat = n => ({hat: n});
  L.$rng = (o, a, b) => { const n = o.length; const rs = x => x === null ? null : x.hat !== undefined ? n - x.hat : x; let s = rs(a), e = rs(b); if(s === null) s = 0; if(e === null) e = n; if(s < 0 || e > n || s > e) throw mkEx('ArgumentOutOfRangeException', "Specified argument was out of the range of valid values."); return typeof o === 'string' ? o.slice(s, e) : o.slice(s, e); };
  L.$dynidx = (o, i) => { if(o == null) throw mkEx('NullReferenceException'); if(o instanceof $Dict) return o.$get(i); return o[i]; };
  const num = (a, b) => typeof a === 'bigint' || typeof b === 'bigint' ? [BigInt(a), BigInt(b)] : [a, b];
  L.$dop = (op, a, b) => {
    if(op === '+' && (typeof a === 'string' || typeof b === 'string')) return str(a) + str(b);
    if(op === '==') return eq(a, b); if(op === '!=') return !eq(a, b);
    if(a == null || b == null) throw mkEx('NullReferenceException');
    [a, b] = num(a, b);
    switch(op){ case '+': return a + b; case '-': return a - b; case '*': return a * b; case '/': return typeof a === 'bigint' ? a / b : Number.isInteger(a) && Number.isInteger(b) ? (b === 0 ? (() => { throw DBZ(); })() : Math.trunc(a / b)) : a / b; case '%': return a % b; case '<': return a < b; case '>': return a > b; case '<=': return a <= b; case '>=': return a >= b; case '&': return a & b; case '|': return a | b; case '^': return a ^ b; }
    throw mkEx('NotSupportedException', 'Operator ' + op);
  };
  L.$dop1 = (op, x) => op === '-' ? -x : op === '!' ? !x : op === '~' ? ~x : +x;
  const it = x => {
    if(Array.isArray(x)) return x; if(x == null) throw mkEx('ArgumentNullException', "Value cannot be null. (Parameter 'source')");
    if(typeof x === 'string') return Array.from(x);
    if(x.$arr) return x.$arr(); if(x[Symbol.iterator]) return x;
    if(x.GetEnumerator){ const e = x.GetEnumerator(); return {*[Symbol.iterator](){ while(e.MoveNext()) yield e.Current; }}; }
    throw mkEx('InvalidOperationException', 'Object is not enumerable.');
  };
  L.$it = it;
  const toA = x => Array.isArray(x) ? x : Array.from(it(x));
  const asCmp = c => c == null ? cmp : typeof c === 'function' ? c : (a, b) => c.Compare(a, b);
  // ---------- hash keyed collections ----------
  const prim = k => k === null || k === undefined ? '\u0000N' : typeof k === 'object' ? null : k;
  const kf = k => { const p = prim(k); if(p !== null) return (typeof k === 'bigint' ? '\u0000b' : typeof k === 'boolean' ? '\u0000t' : '') + p; if(Array.isArray(k)) return '\u0000[' + k.map(x => String(kf(x)) ).join('\u0001') + ']'; return null; };
  const custom_ = k => k !== null && typeof k === 'object' && !Array.isArray(k) && k.Equals !== $Obj.prototype.Equals;
  class $KVP extends $Obj { constructor(k, v){ super(); this.Key = k; this.Value = v; } ToString(){ return '[' + str(this.Key) + ', ' + str(this.Value) + ']'; } Deconstruct(a, b){ a.v = this.Key; b.v = this.Value; } Equals(o){ return o instanceof $KVP && eq(this.Key, o.Key) && eq(this.Value, o.Value); } GetHashCode(){ return hashAll([this.Key, this.Value]); } }
  L.$KVP = $KVP;
  class KM {
    constructor(sorted, cmpf){ this.m = new Map(); this.h = new Map(); this.sorted = sorted; this.cf = asCmp(cmpf); this.cache = null; }
    find(k){ if(custom_(k)){ const b = this.h.get(k.GetHashCode()); if(b) for(const e of b) if(e.Key === k || e.Key.Equals(k)) return e; return undefined; } const id = kf(k); return this.m.get(id !== null ? id : k); }
    add(e){ const k = e.Key; this.cache = null; if(custom_(k)){ const hc = k.GetHashCode(); let b = this.h.get(hc); if(!b) this.h.set(hc, b = []); b.push(e); this.m.set(e, e); } else { const id = kf(k); this.m.set(id !== null ? id : k, e); } }
    del(e){ this.cache = null; const k = e.Key; if(custom_(k)){ const b = this.h.get(k.GetHashCode()); b.splice(b.indexOf(e), 1); this.m.delete(e); } else { const id = kf(k); this.m.delete(id !== null ? id : k); } }
    get size(){ return this.m.size; }
    ents(){ if(!this.sorted) return Array.from(this.m.values()); if(!this.cache){ const c = this.cf; this.cache = Array.from(this.m.values()).sort((a, b) => c(a.Key, b.Key)); } return this.cache; }
    clear(){ this.m.clear(); this.h.clear(); this.cache = null; }
  }
  const kmiss = k => mkEx('KeyNotFoundException', `The given key '${str(k)}' was not present in the dictionary.`);
  class $Dict extends $Obj {
    constructor(src, c, sorted){ super(); this.k = new KM(sorted, c); if(src) for(const e of it(src)) this.$set(e.Key, e.Value); }
    static from(src){ return new this(src); }
    get Count(){ return this.k.size; }
    get Keys(){ return this.k.ents().map(e => e.Key); } get Values(){ return this.k.ents().map(e => e.Value); }
    $arr(){ return this.k.ents().slice(); }
    $get(key){ const e = this.k.find(key); if(!e){ if(key == null) throw mkEx('ArgumentNullException', "Value cannot be null. (Parameter 'key')"); throw kmiss(key); } return e.Value; }
    $set(key, v){ if(key == null) throw mkEx('ArgumentNullException', "Value cannot be null. (Parameter 'key')"); const e = this.k.find(key); if(e) e.Value = v; else this.k.add(new $KVP(key, v)); return v; }
    Add(key, v){ if(key == null) throw mkEx('ArgumentNullException', "Value cannot be null. (Parameter 'key')"); if(this.k.find(key)) throw mkEx('ArgumentException', `An item with the same key has already been added. Key: ${str(key)}`); this.k.add(new $KVP(key, v)); }
    TryAdd(key, v){ if(this.k.find(key)) return false; this.k.add(new $KVP(key, v)); return true; }
    TryGetValue(key, r, d){ const e = this.k.find(key); if(e){ r.v = e.Value; return true; } r.v = d; return false; }
    ContainsKey(key){ return !!this.k.find(key); }
    ContainsValue(v){ return this.k.ents().some(e => eq(e.Value, v)); }
    Remove(key, r){ const e = this.k.find(key); if(!e) return false; if(r) r.v = e.Value; this.k.del(e); return true; }
    Clear(){ this.k.clear(); }
    GetValueOrDefault(key, d){ const e = this.k.find(key); return e ? e.Value : d; }
    EnsureCapacity(){ return 0; }
    ToString(){ return 'System.Collections.Generic.Dictionary`2'; }
  }
  L.$Dict = $Dict;
  L.$SDict = class $SDict extends $Dict { constructor(src, c){ super(src, c, true); } };
  class $Set extends $Obj {
    constructor(src, c, sorted){ super(); this.k = new KM(sorted, c); if(src) for(const x of it(src)) this.Add(x); }
    get Count(){ return this.k.size; } get Min(){ const a = this.k.ents(); return a.length ? a[0].Key : undefined; } get Max(){ const a = this.k.ents(); return a.length ? a[a.length - 1].Key : undefined; }
    $arr(){ return this.k.ents().map(e => e.Key); }
    Add(x){ if(this.k.find(x)) return false; this.k.add({Key: x}); return true; }
    Contains(x){ return !!this.k.find(x); }
    Remove(x){ const e = this.k.find(x); if(!e) return false; this.k.del(e); return true; }
    Clear(){ this.k.clear(); }
    UnionWith(o){ for(const x of toA(o)) this.Add(x); }
    IntersectWith(o){ const s = new $Set(o); for(const x of this.$arr()) if(!s.Contains(x)) this.Remove(x); }
    ExceptWith(o){ for(const x of toA(o)) this.Remove(x); }
    SymmetricExceptWith(o){ for(const x of toA(new $Set(o))) this.Contains(x) ? this.Remove(x) : this.Add(x); }
    IsSubsetOf(o){ const s = new $Set(o); return this.$arr().every(x => s.Contains(x)); }
    IsSupersetOf(o){ return toA(o).every(x => this.Contains(x)); }
    IsProperSubsetOf(o){ const s = new $Set(o); return this.IsSubsetOf(s) && s.Count > this.Count; }
    IsProperSupersetOf(o){ const s = new $Set(o); return this.IsSupersetOf(s) && this.Count > s.Count; }
    Overlaps(o){ return toA(o).some(x => this.Contains(x)); }
    SetEquals(o){ const s = new $Set(o); return s.Count === this.Count && this.IsSubsetOf(s); }
    RemoveWhere(f){ let n = 0; for(const x of this.$arr()) if(f(x)){ this.Remove(x); n++; } return n; }
    TryGetValue(x, r, d){ const e = this.k.find(x); if(e){ r.v = e.Key; return true; } r.v = d; return false; }
    GetViewBetween(a, b){ const s = new $SSet(); for(const x of this.$arr()) if(cmp(x, a) >= 0 && cmp(x, b) <= 0) s.Add(x); return s; }
    ToString(){ return 'System.Collections.Generic.HashSet`1'; }
  }
  class $SSet extends $Set { constructor(src, c){ super(src, c, true); } }
  L.$Set = $Set; L.$SSet = $SSet;
  class $Queue extends $Obj { constructor(src){ super(); this.a = src ? Array.from(it(src)) : []; this.h = 0; }
    get Count(){ return this.a.length - this.h; } $arr(){ return this.a.slice(this.h); }
    Enqueue(x){ this.a.push(x); }
    Dequeue(){ if(this.h >= this.a.length) throw mkEx('InvalidOperationException', 'Queue empty.'); const x = this.a[this.h]; this.a[this.h++] = undefined; if(this.h > 1024 && this.h * 2 > this.a.length){ this.a = this.a.slice(this.h); this.h = 0; } return x; }
    Peek(){ if(this.h >= this.a.length) throw mkEx('InvalidOperationException', 'Queue empty.'); return this.a[this.h]; }
    TryDequeue(r, d){ if(this.h >= this.a.length){ r.v = d; return false; } r.v = this.Dequeue(); return true; }
    TryPeek(r, d){ if(this.h >= this.a.length){ r.v = d; return false; } r.v = this.a[this.h]; return true; }
    Clear(){ this.a = []; this.h = 0; } Contains(x){ return this.$arr().some(y => eq(x, y)); } ToArray(){ return this.$arr(); } ToString(){ return 'System.Collections.Generic.Queue`1'; } }
  class $Stack extends $Obj { constructor(src){ super(); this.a = src ? Array.from(it(src)) : []; }
    get Count(){ return this.a.length; } $arr(){ return this.a.slice().reverse(); }
    Push(x){ this.a.push(x); } Pop(){ if(!this.a.length) throw mkEx('InvalidOperationException', 'Stack empty.'); return this.a.pop(); } Peek(){ if(!this.a.length) throw mkEx('InvalidOperationException', 'Stack empty.'); return this.a[this.a.length - 1]; }
    TryPop(r, d){ if(!this.a.length){ r.v = d; return false; } r.v = this.a.pop(); return true; } TryPeek(r, d){ if(!this.a.length){ r.v = d; return false; } r.v = this.a[this.a.length - 1]; return true; }
    Clear(){ this.a = []; } Contains(x){ return this.a.some(y => eq(x, y)); } ToArray(){ return this.$arr(); } ToString(){ return 'System.Collections.Generic.Stack`1'; } }
  L.$Queue = $Queue; L.$Stack = $Stack;
  class LNode { constructor(v){ this.Value = v; this.Next = null; this.Previous = null; this.List = null; } }
  L.$LL = class $LL extends $Obj { constructor(src){ super(); this.First = null; this.Last = null; this.n = 0; if(src) for(const x of it(src)) this.AddLast(x); }
    get Count(){ return this.n; } $arr(){ const r = []; for(let p = this.First; p; p = p.Next) r.push(p.Value); return r; }
    AddFirst(v){ const nd = v instanceof LNode ? v : new LNode(v); nd.Next = this.First; nd.Previous = null; if(this.First) this.First.Previous = nd; else this.Last = nd; this.First = nd; this.n++; return nd; }
    AddLast(v){ const nd = v instanceof LNode ? v : new LNode(v); nd.Previous = this.Last; nd.Next = null; if(this.Last) this.Last.Next = nd; else this.First = nd; this.Last = nd; this.n++; return nd; }
    $rm(nd){ if(nd.Previous) nd.Previous.Next = nd.Next; else this.First = nd.Next; if(nd.Next) nd.Next.Previous = nd.Previous; else this.Last = nd.Previous; this.n--; }
    RemoveFirst(){ if(!this.First) throw mkEx('InvalidOperationException', 'The LinkedList is empty.'); this.$rm(this.First); } RemoveLast(){ if(!this.Last) throw mkEx('InvalidOperationException', 'The LinkedList is empty.'); this.$rm(this.Last); }
    Remove(v){ const nd = v instanceof LNode ? v : this.Find(v); if(!nd) return false; this.$rm(nd); return true; }
    Find(v){ for(let p = this.First; p; p = p.Next) if(eq(p.Value, v)) return p; return null; } Contains(v){ return !!this.Find(v); } Clear(){ this.First = this.Last = null; this.n = 0; } ToString(){ return 'System.Collections.Generic.LinkedList`1'; } };
  L.$PQ = class $PQ extends $Obj { constructor(c){ super(); this.n = []; this.c = c ? asCmp(c) : cmp; }
    get Count(){ return this.n.length; } $arr(){ return this.n.map(x => x[0]); }
    Enqueue(e, p){ const n = this.n; let i = n.length; n.push(null); const nd = [e, p]; while(i > 0){ const par = (i - 1) >> 2; if(this.c(p, n[par][1]) < 0){ n[i] = n[par]; i = par; } else break; } n[i] = nd; }
    $pop(){ const n = this.n; const root = n[0]; const last = n.pop(); const sz = n.length; if(sz > 0){ let i = 0, c; while((c = (i << 2) + 1) < sz){ let mi = c, mc = n[c]; const ub = Math.min(c + 4, sz); for(let j = c + 1; j < ub; j++) if(this.c(n[j][1], mc[1]) < 0){ mc = n[j]; mi = j; } if(this.c(last[1], mc[1]) <= 0) break; n[i] = mc; i = mi; } n[i] = last; } return root; }
    Dequeue(){ if(!this.n.length) throw mkEx('InvalidOperationException', 'Queue empty.'); return this.$pop()[0]; }
    Peek(){ if(!this.n.length) throw mkEx('InvalidOperationException', 'Queue empty.'); return this.n[0][0]; }
    TryDequeue(re, rp, de, dp){ if(!this.n.length){ re.v = de; rp.v = dp; return false; } const x = this.$pop(); re.v = x[0]; rp.v = x[1]; return true; }
    TryPeek(re, rp, de, dp){ if(!this.n.length){ re.v = de; rp.v = dp; return false; } re.v = this.n[0][0]; rp.v = this.n[0][1]; return true; }
    EnqueueDequeue(e, p){ this.Enqueue(e, p); return this.Dequeue(); } Clear(){ this.n = []; } };
  // ---------- StringBuilder ----------
  L.$SB = class $SB extends $Obj { constructor(s){ super(); this.s = s || ''; }
    get Length(){ return this.s.length; } set Length(n){ this.s = n <= this.s.length ? this.s.slice(0, n) : this.s.padEnd(n, '\0'); } get Capacity(){ return Math.max(16, this.s.length); }
    Append(x, n){ if(Array.isArray(x)) x = x.join(''); this.s += typeof n === 'number' ? str(x).repeat(n) : str(x); return this; }
    AppendLine(x){ this.s += (x === undefined ? '' : str(x)) + '\n'; return this; } AppendFormat(f, ...a){ this.s += fmt(f, a.length === 1 && Array.isArray(a[0]) ? a[0] : a); return this; }
    Insert(i, x){ if(i < 0 || i > this.s.length) throw mkEx('ArgumentOutOfRangeException', "Index was out of range. Must be non-negative and less than or equal to the size of the collection. (Parameter 'index')"); this.s = this.s.slice(0, i) + str(x) + this.s.slice(i); return this; }
    Remove(i, n){ if(i < 0 || n < 0 || i + n > this.s.length) throw mkEx('ArgumentOutOfRangeException', 'Index and length must refer to a location within the string.'); this.s = this.s.slice(0, i) + this.s.slice(i + n); return this; }
    Replace(a, b){ this.s = this.s.split(a).join(b); return this; } Clear(){ this.s = ''; return this; } ToString(){ return this.s; } Equals(o){ return o instanceof L.$SB && o.s === this.s; }
    $at(i){ if(i < 0 || i >= this.s.length) throw mkEx('IndexOutOfRangeException', 'Index was outside the bounds of the array.'); return this.s[i]; } };
  // ---------- Random (.NET compatible when seeded) ----------
  L.$Rnd = class $Rnd extends $Obj { constructor(seed){ super(); if(seed === undefined || seed === null) seed = (Date.now() ^ (Math.random() * 2147483647)) | 0; const S = new Array(56).fill(0); const MB = 2147483647; let sub = seed === -2147483648 ? MB : Math.abs(seed); let mj = 161803398 - sub; S[55] = mj; let mk_ = 1; for(let i = 1; i < 55; i++){ const ii = (21 * i) % 55; S[ii] = mk_; mk_ = mj - mk_; if(mk_ < 0) mk_ += MB; mj = S[ii]; } for(let k = 1; k < 5; k++) for(let i = 1; i < 56; i++){ S[i] -= S[1 + (i + 30) % 55]; if(S[i] < 0) S[i] += MB; } this.S = S; this.a = 0; this.b = 21; }
    $s(){ const S = this.S; let a = this.a + 1, b = this.b + 1; if(a >= 56) a = 1; if(b >= 56) b = 1; let r = S[a] - S[b]; if(r === 2147483647) r--; if(r < 0) r += 2147483647; S[a] = r; this.a = a; this.b = b; return r; }
    $d(){ return this.$s() * (1.0 / 2147483647); }
    Next(a, b){ if(a === undefined) return this.$s(); if(b === undefined){ if(a < 0) throw mkEx('ArgumentOutOfRangeException', "'maxValue' must be greater than zero. (Parameter 'maxValue')"); return Math.floor(this.$d() * a); } if(a > b) throw mkEx('ArgumentOutOfRangeException', "'minValue' cannot be greater than maxValue. (Parameter 'minValue')"); return Math.floor(this.$d() * (b - a)) + a; }
    NextDouble(){ return this.$d(); } NextSingle(){ return Math.fround(this.$d()); } NextInt64(a, b){ if(a === undefined){ a = 0n; b = 9223372036854775807n; } else if(b === undefined){ b = a; a = 0n; } const r = BigInt(Math.floor(this.$d() * 4503599627370496)) * 2048n + BigInt(this.$s() & 2047); return a + r % (b - a); }
    NextBytes(arr){ for(let i = 0; i < arr.length; i++) arr[i] = this.$s() % 256; } };
  // ---------- Stopwatch, TimeSpan, DateTime ----------
  const now = () => typeof performance !== 'undefined' ? performance.now() : Date.now();
  class $TS extends $Obj { constructor(ms){ super(); this.ms = ms; }
    static make(...a){ if(a.length === 1) return new $TS(Number(a[0]) / 10000); if(a.length === 3) return new $TS(((a[0] * 60 + a[1]) * 60 + a[2]) * 1000); if(a.length === 4) return new $TS((((a[0] * 24 + a[1]) * 60 + a[2]) * 60 + a[3]) * 1000); return new $TS((((a[0] * 24 + a[1]) * 60 + a[2]) * 60 + a[3]) * 1000 + (a[4] || 0)); }
    get TotalMilliseconds(){ return this.ms; } get TotalSeconds(){ return this.ms / 1000; } get TotalMinutes(){ return this.ms / 60000; } get TotalHours(){ return this.ms / 3600000; } get TotalDays(){ return this.ms / 86400000; }
    get Milliseconds(){ return Math.trunc(this.ms % 1000); } get Seconds(){ return Math.trunc(this.ms / 1000) % 60; } get Minutes(){ return Math.trunc(this.ms / 60000) % 60; } get Hours(){ return Math.trunc(this.ms / 3600000) % 24; } get Days(){ return Math.trunc(this.ms / 86400000); } get Ticks(){ return BigInt(Math.round(this.ms * 10000)); }
    ToString(){ const a = Math.abs(this.ms), p = n => String(n).padStart(2, '0'); const d = Math.trunc(a / 86400000), h = Math.trunc(a / 3600000) % 24, m = Math.trunc(a / 60000) % 60, s = Math.trunc(a / 1000) % 60, fr = Math.round((a % 1000) * 10000); return (this.ms < 0 ? '-' : '') + (d ? d + '.' : '') + p(h) + ':' + p(m) + ':' + p(s) + (fr ? '.' + String(fr).padStart(7, '0') : ''); }
    CompareTo(o){ return ocmp(this.ms, o.ms); } Equals(o){ return o instanceof $TS && o.ms === this.ms; } GetHashCode(){ return hash(this.ms); } }
  L.$TS = $TS;
  L.$SW = class $SW extends $Obj { constructor(){ super(); this.t = 0; this.st = null; } Start(){ if(this.st === null) this.st = now(); } Stop(){ if(this.st !== null){ this.t += now() - this.st; this.st = null; } } Reset(){ this.t = 0; this.st = null; } Restart(){ this.t = 0; this.st = now(); }
    get $e(){ return this.t + (this.st !== null ? now() - this.st : 0); } get ElapsedMilliseconds(){ return BigInt(Math.floor(this.$e)); } get Elapsed(){ return new $TS(this.$e); } get ElapsedTicks(){ return BigInt(Math.floor(this.$e * 1e6)); } get IsRunning(){ return this.st !== null; } };
  const DAYS = ['Sunday', 'Monday', 'Tuesday', 'Wednesday', 'Thursday', 'Friday', 'Saturday'], MON = ['January', 'February', 'March', 'April', 'May', 'June', 'July', 'August', 'September', 'October', 'November', 'December'];
  class $DT extends $Obj { constructor(y, mo, d, h, mi, s, ms){ super(); if(y === undefined) this.d = new Date(1, 0, 1); else if(mo === undefined) this.d = new Date(Number(y) / 10000 - 62135596800000); else { this.d = new Date(y, mo - 1, d, h || 0, mi || 0, s || 0, ms || 0); this.d.setFullYear(y); } }
    static $w(d){ const r = new $DT(); r.d = d; return r; } static now(){ return $DT.$w(new Date()); } static today(){ const n = new Date(); return $DT.$w(new Date(n.getFullYear(), n.getMonth(), n.getDate())); } static min(){ return new $DT(1, 1, 1); } static max(){ return new $DT(9999, 12, 31, 23, 59, 59, 999); }
    get Year(){ return this.d.getFullYear(); } get Month(){ return this.d.getMonth() + 1; } get Day(){ return this.d.getDate(); } get Hour(){ return this.d.getHours(); } get Minute(){ return this.d.getMinutes(); } get Second(){ return this.d.getSeconds(); } get Millisecond(){ return this.d.getMilliseconds(); } get DayOfWeek(){ return this.d.getDay(); }
    get DayOfYear(){ return Math.round((new Date(this.Year, this.d.getMonth(), this.Day) - new Date(this.Year, 0, 1)) / 86400000) + 1; } get Date(){ return new $DT(this.Year, this.Month, this.Day); } get Ticks(){ return BigInt(this.d.getTime() + 62135596800000) * 10000n; } get TimeOfDay(){ return new $TS(((this.Hour * 60 + this.Minute) * 60 + this.Second) * 1000 + this.Millisecond); }
    $add(f){ const r = new Date(this.d.getTime()); f(r); return $DT.$w(r); }
    AddDays(n){ return $DT.$w(new Date(this.d.getTime() + n * 86400000)); } AddHours(n){ return $DT.$w(new Date(this.d.getTime() + n * 3600000)); } AddMinutes(n){ return $DT.$w(new Date(this.d.getTime() + n * 60000)); } AddSeconds(n){ return $DT.$w(new Date(this.d.getTime() + n * 1000)); } AddMilliseconds(n){ return $DT.$w(new Date(this.d.getTime() + n)); }
    AddMonths(n){ return this.$add(r => { const day = r.getDate(); r.setDate(1); r.setMonth(r.getMonth() + n); r.setDate(Math.min(day, new Date(r.getFullYear(), r.getMonth() + 1, 0).getDate())); }); } AddYears(n){ return this.AddMonths(12 * n); }
    Subtract(o){ return o instanceof $TS ? $DT.$w(new Date(this.d.getTime() - o.ms)) : new $TS(this.d.getTime() - o.d.getTime()); } CompareTo(o){ return ocmp(this.d.getTime(), o.d.getTime()); } Equals(o){ return o instanceof $DT && +o.d === +this.d; } GetHashCode(){ return hash(this.d.getTime()); }
    ToShortDateString(){ return `${this.Month}/${this.Day}/${this.Year}`; } ToLongDateString(){ return `${DAYS[this.DayOfWeek]}, ${MON[this.d.getMonth()]} ${this.Day}, ${this.Year}`; } ToShortTimeString(){ const h = this.Hour % 12 || 12; return `${h}:${String(this.Minute).padStart(2, '0')} ${this.Hour < 12 ? 'AM' : 'PM'}`; } ToLongTimeString(){ const h = this.Hour % 12 || 12; return `${h}:${String(this.Minute).padStart(2, '0')}:${String(this.Second).padStart(2, '0')} ${this.Hour < 12 ? 'AM' : 'PM'}`; }
    ToString(f){ if(f === undefined || f === null) return this.ToShortDateString() + ' ' + this.ToLongTimeString(); const p = (n, w = 2) => String(n).padStart(w, '0'); const h12 = this.Hour % 12 || 12;
      if(f.length === 1){ if(f === 'd') return this.ToShortDateString(); if(f === 'D') return this.ToLongDateString(); if(f === 't') return this.ToShortTimeString(); if(f === 'T') return this.ToLongTimeString(); if(f === 'G') return this.ToString(); if(f === 'o' || f === 'O' || f === 's') return `${p(this.Year, 4)}-${p(this.Month)}-${p(this.Day)}T${p(this.Hour)}:${p(this.Minute)}:${p(this.Second)}` + (f === 's' ? '' : '.' + p(this.Millisecond, 3) + '0000'); }
      return f.replace(/yyyy|yy|MMMM|MMM|MM|M|dddd|ddd|dd|d|HH|H|hh|h|mm|m|ss|s|fff|ff|f|tt|t/g, m => ({yyyy: p(this.Year, 4), yy: p(this.Year % 100), MMMM: MON[this.d.getMonth()], MMM: MON[this.d.getMonth()].slice(0, 3), MM: p(this.Month), M: this.Month, dddd: DAYS[this.DayOfWeek], ddd: DAYS[this.DayOfWeek].slice(0, 3), dd: p(this.Day), d: this.Day, HH: p(this.Hour), H: this.Hour, hh: p(h12), h: h12, mm: p(this.Minute), m: this.Minute, ss: p(this.Second), s: this.Second, fff: p(this.Millisecond, 3), ff: p(this.Millisecond, 3).slice(0, 2), f: p(this.Millisecond, 3)[0], tt: this.Hour < 12 ? 'AM' : 'PM', t: this.Hour < 12 ? 'A' : 'P'})[m]); }
    ToStringF(f){ return this.ToString(f); } }
  L.$DT = $DT;
  L.$Lazy = class $Lazy extends $Obj { constructor(f){ super(); this.f = f; this.has = false; } get Value(){ if(!this.has){ this.v = this.f(); this.has = true; } return this.v; } get IsValueCreated(){ return this.has; } };
  L.$Thread = class $Thread extends $Obj { constructor(f){ super(); this.f = f; } Start(){ if(this.f) this.f(); } Join(){} };
  class $Match extends $Obj { constructor(m){ super(); this.m = m; this.Success = !!m; this.Value = m ? m[0] : ''; this.Index = m ? m.index : 0; this.Length = this.Value.length; this.Groups = m ? Array.from(m, (g, i) => ({Value: g === undefined ? '' : g, Success: g !== undefined, Index: 0, Length: (g || '').length})) : []; } ToString(){ return this.Value; } }
  const mkRe = (p, opts, g) => new RegExp(p.replace(/\(\?<([A-Za-z_]\w*)>/g, '(?<$1>').replace(/\\A/g, '^').replace(/\\z|\\Z/g, '$'), (g ? 'g' : '') + ((opts & 1) ? 'i' : '') + ((opts & 2) ? 'm' : '') + ((opts & 16) ? 's' : ''));
  L.$Regex = class $Regex extends $Obj { constructor(p, o){ super(); this.p = p; this.o = o || 0; }
    IsMatch(s){ return mkRe(this.p, this.o).test(s); } Match(s){ return new $Match(mkRe(this.p, this.o).exec(s)); } Matches(s){ return Array.from(s.matchAll(mkRe(this.p, this.o, true)), m => new $Match(m)); }
    Replace(s, r){ return typeof r === 'function' ? s.replace(mkRe(this.p, this.o, true), (...a) => r(new $Match(Object.assign(a.slice(0, -2).filter(x => typeof x !== 'object'), {index: a[a.length - 2]})))) : s.replace(mkRe(this.p, this.o, true), r.replace(/\$\{(\w+)\}/g, '$<$1>')); } Split(s){ return s.split(mkRe(this.p, this.o)); } };
  // ---------- string methods ----------
  const ic = c => c === 1 || c === 3 || c === 5;
  const sbound = (m) => mkEx('ArgumentOutOfRangeException', m);
  const chars = a => a.length === 1 && Array.isArray(a[0]) ? a[0] : a;
  const wsRe = /[\s ]/;
  const S = {
    Substring(s, i, n){ if(i < 0 || i > s.length) throw sbound("Index and length must refer to a location within the string. (Parameter 'length')"); if(n === undefined) return s.slice(i); if(n < 0 || i + n > s.length) throw sbound("Index and length must refer to a location within the string. (Parameter 'length')"); return s.substr(i, n); },
    IndexOf(s, x, a, b, c){ let st = 0, cmpm = 0; if(typeof a === 'number') st = a; if(typeof b === 'number' && typeof c === 'number') cmpm = c; else if(typeof b === 'number' && typeof a === 'number' && b <= 5 && typeof x === 'string' && x.length > 1 && false) cmpm = b; if(typeof a === 'number' && b === undefined && false) {} if(st > s.length || st < 0) throw sbound("startIndex ('" + st + "') must be less than or equal to the string's length."); let r; if(typeof b === 'number' && c === undefined) { r = s.slice(0, Math.min(s.length, st + b)).indexOf(x, st); } else r = (ic(cmpm) ? s.toLowerCase().indexOf(x.toLowerCase(), st) : s.indexOf(x, st)); return r; },
    LastIndexOf(s, x, st){ return st === undefined ? s.lastIndexOf(x) : s.lastIndexOf(x, st); },
    IndexOfAny(s, cs, st){ cs = chars([cs]); for(let i = st || 0; i < s.length; i++) if(cs.includes(s[i])) return i; return -1; },
    Contains(s, x, c){ return ic(c) ? s.toLowerCase().includes(x.toLowerCase()) : s.includes(x); },
    StartsWith(s, x, c){ if(x === null) throw mkEx('ArgumentNullException', "Value cannot be null. (Parameter 'value')"); return ic(c) ? s.toLowerCase().startsWith(x.toLowerCase()) : s.startsWith(x); },
    EndsWith(s, x, c){ if(x === null) throw mkEx('ArgumentNullException', "Value cannot be null. (Parameter 'value')"); return ic(c) ? s.toLowerCase().endsWith(x.toLowerCase()) : s.endsWith(x); },
    ToUpper(s){ return s.toUpperCase(); }, ToLower(s){ return s.toLowerCase(); }, ToUpperInvariant(s){ return s.toUpperCase(); }, ToLowerInvariant(s){ return s.toLowerCase(); },
    Trim(s, ...c){ c = chars(c); if(!c.length) return s.trim(); let i = 0, j = s.length; while(i < j && c.includes(s[i])) i++; while(j > i && c.includes(s[j - 1])) j--; return s.slice(i, j); },
    TrimStart(s, ...c){ c = chars(c); if(!c.length) return s.trimStart(); let i = 0; while(i < s.length && c.includes(s[i])) i++; return s.slice(i); },
    TrimEnd(s, ...c){ c = chars(c); if(!c.length) return s.trimEnd(); let j = s.length; while(j > 0 && c.includes(s[j - 1])) j--; return s.slice(0, j); },
    Split(s, sep, a, b){ let cnt = Infinity, opt = 0; if(typeof a === 'number'){ if(typeof b === 'number'){ cnt = a; opt = b; } else opt = a; } let parts; const seps = sep === undefined || sep === null ? [] : Array.isArray(sep) ? sep : [sep];
      if(!seps.length || seps.every(x => x === '')){ parts = s.split(/[\s ]+/); if(parts[0] === '') parts.shift(); if(parts.length && parts[parts.length - 1] === '') parts.pop(); if(!s.length) parts = ['']; }
      else { parts = []; let cur = '', i = 0; while(i < s.length){ let hit = null; for(const x of seps) if(x !== '' && s.startsWith(x, i) && (hit === null || x.length > hit.length)) hit = x; if(hit !== null && parts.length < cnt - 1){ parts.push(cur); cur = ''; i += hit.length; } else cur += s[i++]; } parts.push(cur); }
      if(opt & 2) parts = parts.map(p => p.trim()); if(opt & 1) parts = parts.filter(p => p !== ''); return parts; },
    Replace(s, a, b){ if(a === '') throw mkEx('ArgumentException', "String cannot be of zero length. (Parameter 'oldValue')"); return s.split(a).join(b == null ? '' : b); },
    Insert(s, i, x){ if(i < 0 || i > s.length) throw sbound("Index was out of range. Must be non-negative and less than or equal to the size of the collection. (Parameter 'startIndex')"); return s.slice(0, i) + x + s.slice(i); },
    Remove(s, i, n){ if(i < 0 || i > s.length || n !== undefined && (n < 0 || i + n > s.length)) throw sbound("Index and count must refer to a location within the string. (Parameter 'count')"); return n === undefined ? s.slice(0, i) : s.slice(0, i) + s.slice(i + n); },
    PadLeft(s, n, c){ return s.padStart(n, c || ' '); }, PadRight(s, n, c){ return s.padEnd(n, c || ' '); },
    ToCharArray(s){ return Array.from(s); }, CompareTo(s, o){ return cmp(s, o); }, Equals(s, o, c){ return ic(c) ? s.toLowerCase() === (o || '').toLowerCase() : s === o; }, ToString(s){ return s; }, GetHashCode(s){ return strHash(s); }, Normalize(s){ return s.normalize(); }, Clone(s){ return s; }, GetType(s){ return $typeof('string'); }, CompareOrdinal(s, o){ return ocmp(s, o); }, EnumerateRunes(s){ return Array.from(s); },
  };
  L.$S = S;
  // ---------- array / list methods ----------
  const lim = (a, i, n) => { if(i < 0 || n < 0 || i + n > a.length) throw mkEx('ArgumentException', 'Offset and length were out of bounds for the array or count is greater than the number of elements from index to the end of the source collection.'); };
  const A = {
    Add(a, x){ a.push(x); }, AddRange(a, o){ for(const x of Array.from(it(o))) a.push(x); },
    Insert(a, i, x){ if(i < 0 || i > a.length) throw lerr(); a.splice(i, 0, x); }, InsertRange(a, i, o){ a.splice(i, 0, ...Array.from(it(o))); },
    Remove(a, x){ const i = a.findIndex(y => eq(x, y)); if(i < 0) return false; a.splice(i, 1); return true; }, RemoveAt(a, i){ if(i < 0 || i >= a.length) throw lerr(); a.splice(i, 1); },
    RemoveAll(a, f){ let n = 0; for(let i = a.length - 1; i >= 0; i--) if(f(a[i])){ a.splice(i, 1); n++; } return n; }, RemoveRange(a, i, n){ lim(a, i, n); a.splice(i, n); },
    Clear(a){ a.length = 0; }, Contains(a, x){ return a.some(y => eq(x, y)); },
    IndexOf(a, x, st){ for(let i = st || 0; i < a.length; i++) if(eq(x, a[i])) return i; return -1; }, LastIndexOf(a, x){ for(let i = a.length - 1; i >= 0; i--) if(eq(x, a[i])) return i; return -1; },
    Sort(a, x, y, z){ let c = cmp, lo = 0, hi = a.length; if(typeof x === 'number'){ lo = x; hi = x + y; c = asCmp(z); } else if(x) c = asCmp(x); const seg = a.slice(lo, hi).sort(c); for(let i = 0; i < seg.length; i++) a[lo + i] = seg[i]; },
    Reverse(a, i, n){ if(i === undefined) a.reverse(); else { const s = a.slice(i, i + n).reverse(); for(let k = 0; k < s.length; k++) a[i + k] = s[k]; } },
    Find(a, f){ for(const x of a) if(f(x)) return x; return undefined; }, FindAll(a, f){ return a.filter(f); }, FindIndex(a, f, st){ for(let i = st || 0; i < a.length; i++) if(f(a[i])) return i; return -1; },
    FindLast(a, f){ for(let i = a.length - 1; i >= 0; i--) if(f(a[i])) return a[i]; return undefined; }, FindLastIndex(a, f){ for(let i = a.length - 1; i >= 0; i--) if(f(a[i])) return i; return -1; },
    Exists(a, f){ return a.some(f); }, TrueForAll(a, f){ return a.every(f); }, ForEach(a, f){ for(const x of a.slice()) f(x); }, ToArray(a){ return a.slice(); },
    GetRange(a, i, n){ lim(a, i, n); return a.slice(i, i + n); }, CopyTo(a, d, i){ const di = Array.isArray(d) ? (i || 0) : 0; for(let k = 0; k < a.length; k++) d[di + k] = a[k]; },
    BinarySearch(a, x, c){ const f = asCmp(c); let lo = 0, hi = a.length - 1; while(lo <= hi){ const m = (lo + hi) >> 1; const r = f(a[m], x); if(r === 0) return m; if(r < 0) lo = m + 1; else hi = m - 1; } return ~lo; },
    ConvertAll(a, f){ return a.map(x => f(x)); }, AsReadOnly(a){ return a; }, ToString(a){ return 'System.Collections.Generic.List`1'; }, Equals(a, b){ return a === b; }, GetHashCode(a){ return hash(a); }, TrimExcess(){}, EnsureCapacity(){ return 0; }, GetType(a){ return $typeof('List<object>'); },
    GetLength(a, d){ for(let i = 0; i < d; i++) a = a[0]; return a.length; }, Clone(a){ return a.slice(); }, GetUpperBound(a, d){ return A.GetLength(a, d) - 1; }, GetLowerBound(){ return 0; },
  };
  L.$A = A;
  // ---------- LINQ ----------
  const empty = () => mkEx('InvalidOperationException', 'Sequence contains no elements');
  const lazy = f => ({[Symbol.iterator]: f});
  const isArr = Array.isArray;
  const sortBy = (base, keys) => { const idx = base.map((x, i) => i); const ks = keys.map(k => base.map(x => k.f(x))); idx.sort((i, j) => { for(let q = 0; q < keys.length; q++){ const c = keys[q].c(ks[q][i], ks[q][j]); if(c) return keys[q].d ? -c : c; } return i - j; }); const r = idx.map(i => base[i]); r.$base = base; r.$keys = keys; return r; };
  const grp = (k, a) => { a.Key = k; return a; };
  const Q = {
    Where(s, f){ if(isArr(s)){ if(f.length > 1) return s.filter((x, i) => f(x, i)); return s.filter(x => f(x)); } return lazy(function*(){ let i = 0; for(const x of it(s)) if(f(x, i++)) yield x; }); },
    Select(s, f){ if(isArr(s)) return f.length > 1 ? s.map((x, i) => f(x, i)) : s.map(x => f(x)); return lazy(function*(){ let i = 0; for(const x of it(s)) yield f(x, i++); }); },
    SelectMany(s, f){ if(isArr(s)){ const r = []; for(const x of s) for(const y of it(f(x))) r.push(y); return r; } return lazy(function*(){ for(const x of it(s)) yield* it(f(x)); }); },
    OrderBy(s, f, c){ return sortBy(toA(s).slice(), [{f, c: asCmp(c), d: false}]); }, OrderByDescending(s, f, c){ return sortBy(toA(s).slice(), [{f, c: asCmp(c), d: true}]); },
    ThenBy(s, f, c){ return s.$keys ? sortBy(s.$base, s.$keys.concat([{f, c: asCmp(c), d: false}])) : Q.OrderBy(s, f, c); }, ThenByDescending(s, f, c){ return s.$keys ? sortBy(s.$base, s.$keys.concat([{f, c: asCmp(c), d: true}])) : Q.OrderByDescending(s, f, c); },
    Order(s){ return Q.OrderBy(s, x => x); }, OrderDescending(s){ return Q.OrderByDescending(s, x => x); },
    GroupBy(s, kf_, ef){ const d = new $Dict(); const order = []; for(const x of toA(s)){ const k = kf_(x); let g = d.k.find(k); if(!g){ g = new $KVP(k, []); d.k.add(g); order.push(g); } g.Value.push(ef ? ef(x) : x); } return order.map(g => grp(g.Key, g.Value)); },
    ToList(s){ return Array.from(it(s)); }, ToArray(s){ return Array.from(it(s)); }, ToHashSet(s){ return new $Set(s); }, AsEnumerable(s){ return s; }, AsReadOnly(s){ return s; },
    ToDictionary(s, kf_, vf){ const d = new $Dict(); for(const x of it(s)) d.Add(kf_(x), vf ? vf(x) : x); return d; }, ToLookup(s, kf_){ const d = new $Dict(); for(const x of it(s)){ const k = kf_(x); const e = d.k.find(k); if(e) e.Value.push(x); else d.k.add(new $KVP(k, [x])); } return d; },
    Count(s, f){ let n = 0; if(!f && isArr(s)) return s.length; if(!f && s.Count !== undefined) return s.Count; for(const x of it(s)) if(!f || f(x)) n++; return n; }, LongCount(s, f){ return BigInt(Q.Count(s, f)); },
    Any(s, f){ for(const x of it(s)) if(!f || f(x)) return true; return false; }, All(s, f){ for(const x of it(s)) if(!f(x)) return false; return true; },
    First(s, f){ for(const x of it(s)) if(!f || f(x)) return x; throw f ? mkEx('InvalidOperationException', 'Sequence contains no matching element') : empty(); },
    FirstOrDefault(s, f){ for(const x of it(s)) if(!f || f(x)) return x; return undefined; },
    Last(s, f){ const a = toA(s); for(let i = a.length - 1; i >= 0; i--) if(!f || f(a[i])) return a[i]; throw f ? mkEx('InvalidOperationException', 'Sequence contains no matching element') : empty(); },
    LastOrDefault(s, f){ const a = toA(s); for(let i = a.length - 1; i >= 0; i--) if(!f || f(a[i])) return a[i]; return undefined; },
    Single(s, f){ const r = toA(s).filter(x => !f || f(x)); if(r.length === 0) throw f ? mkEx('InvalidOperationException', 'Sequence contains no matching element') : empty(); if(r.length > 1) throw mkEx('InvalidOperationException', 'Sequence contains more than one ' + (f ? 'matching ' : '') + 'element'); return r[0]; },
    SingleOrDefault(s, f){ const r = toA(s).filter(x => !f || f(x)); if(r.length > 1) throw mkEx('InvalidOperationException', 'Sequence contains more than one element'); return r[0]; },
    Contains(s, x){ for(const y of it(s)) if(eq(x, y)) return true; return false; },
    Distinct(s){ const st = new $Set(); const r = []; for(const x of it(s)) if(st.Add(x)) r.push(x); return r; }, DistinctBy(s, f){ const st = new $Set(); const r = []; for(const x of it(s)) if(st.Add(f(x))) r.push(x); return r; },
    Take(s, n){ if(isArr(s)) return s.slice(0, Math.max(0, n)); const r = []; if(n <= 0) return r; for(const x of it(s)){ r.push(x); if(r.length >= n) break; } return r; },
    Skip(s, n){ if(isArr(s)) return s.slice(Math.max(0, n)); return lazy(function*(){ let i = 0; for(const x of it(s)) if(i++ >= n) yield x; }); },
    TakeLast(s, n){ const a = toA(s); return n <= 0 ? [] : a.slice(-n); }, SkipLast(s, n){ const a = toA(s); return a.slice(0, Math.max(0, a.length - n)); },
    TakeWhile(s, f){ const r = []; for(const x of it(s)){ if(!f(x)) break; r.push(x); } return r; }, SkipWhile(s, f){ const a = toA(s); let i = 0; while(i < a.length && f(a[i])) i++; return a.slice(i); },
    Reverse(s){ return toA(s).slice().reverse(); }, Concat(a, b){ return toA(a).concat(toA(b)); }, Union(a, b){ return Q.Distinct(toA(a).concat(toA(b))); },
    Intersect(a, b){ const s = new $Set(b); return Q.Distinct(a).filter(x => s.Contains(x)); }, Except(a, b){ const s = new $Set(b); return Q.Distinct(a).filter(x => !s.Contains(x)); },
    ElementAt(s, i){ const a = toA(s); if(i < 0 || i >= a.length) throw mkEx('ArgumentOutOfRangeException', "Index was out of range. Must be non-negative and less than the size of the collection. (Parameter 'index')"); return a[i]; }, ElementAtOrDefault(s, i){ return toA(s)[i]; },
    SequenceEqual(a, b){ a = toA(a); b = toA(b); return a.length === b.length && a.every((x, i) => eq(x, b[i])); }, DefaultIfEmpty(s){ const a = toA(s); return a.length ? a : [undefined]; }, Append(s, x){ return toA(s).concat([x]); }, Prepend(s, x){ return [x].concat(toA(s)); },
    Chunk(s, n){ const a = toA(s), r = []; for(let i = 0; i < a.length; i += n) r.push(a.slice(i, i + n)); return r; },
    MinBy(s, f){ let best, bk, first = true; for(const x of it(s)){ const k = f(x); if(first || cmp(k, bk) < 0){ best = x; bk = k; first = false; } } if(first) throw empty(); return best; }, MaxBy(s, f){ let best, bk, first = true; for(const x of it(s)){ const k = f(x); if(first || cmp(k, bk) > 0){ best = x; bk = k; first = false; } } if(first) throw empty(); return best; },
    Sum(s, f, big){ let t = big ? 0n : 0; for(const x of it(s)) t += f ? f(x) : x; return t; },
    Min(s, f){ let r, first = true; for(const x of it(s)){ const v = f ? f(x) : x; if(first || cmp(v, r) < 0){ r = v; first = false; } } if(first) throw empty(); return r; },
    Max(s, f){ let r, first = true; for(const x of it(s)){ const v = f ? f(x) : x; if(first || cmp(v, r) > 0){ r = v; first = false; } } if(first) throw empty(); return r; },
    Average(s, f){ let t = 0, n = 0; for(const x of it(s)){ t += Number(f ? f(x) : x); n++; } if(!n) throw empty(); return t / n; },
    Aggregate(s, seed, f, noSeed, res){ const a = toA(s); let acc = seed, i = 0; if(noSeed){ if(!a.length) throw empty(); acc = a[0]; i = 1; } for(; i < a.length; i++) acc = f(acc, a[i]); return res ? res(acc) : acc; },
    Zip(a, b, f){ a = toA(a); b = toA(b); const n = Math.min(a.length, b.length), r = []; for(let i = 0; i < n; i++) r.push(f ? f(a[i], b[i]) : [a[i], b[i]]); return r; },
    Cast(s){ return toA(s); }, OfType(s){ return toA(s).filter(x => x != null); }, ForEach(s, f){ for(const x of toA(s)) f(x); },
    Join(o, i, ok, ik, rs){ const r = []; const ia = toA(i); for(const x of it(o)){ const k = ok(x); for(const y of ia) if(eq(k, ik(y))) r.push(rs(x, y)); } return r; },
    Index(s){ return toA(s).map((x, i) => [i, x]); }, CopyTo(){}, Exists(s, f){ return Q.Any(s, f); },
  };
  L.$Q = Q;
  // ---------- parsing ----------
  const fmtErr = s => mkEx('FormatException', `The input string '${s}' was not in a correct format.`);
  const ovf = t => mkEx('OverflowException', `Value was either too large or too small for ${t === 'int' ? 'an Int32' : t === 'uint' ? 'a UInt32' : 'a ' + NF(t)}.`);
  const RNG = {int: [-2147483648, 2147483647], uint: [0, 4294967295], short: [-32768, 32767], ushort: [0, 65535], byte: [0, 255], sbyte: [-128, 127], long: [-9223372036854775808n, 9223372036854775807n], ulong: [0n, 18446744073709551615n]};
  const parseNum = (t, s0, hex) => {
    if(s0 == null) throw mkEx('ArgumentNullException', "Value cannot be null. (Parameter 's')");
    const s = s0.trim(); const isBig = t === 'long' || t === 'ulong';
    if(t === 'double' || t === 'float' || t === 'decimal'){ if(/^[+-]?(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?$/.test(s)){ return t === 'float' ? Math.fround(+s) : +s; } if(/^[+-]?Infinity$/.test(s)) return s[0] === '-' ? -Infinity : Infinity; if(s === 'NaN') return NaN; throw fmtErr(s0); }
    if(!/^[+-]?\d+$/.test(s)) throw fmtErr(s0);
    const b = BigInt(s); const [lo, hi] = RNG[t]; if(b < BigInt(lo) || b > BigInt(hi)) throw ovf(t); return isBig ? b : Number(b);
  };
  const tryP = (t) => (s, r, ...rest) => { try { r.v = parseNum(t, s); return true; } catch(e){ if(e instanceof Exception){ r.v = t === 'long' || t === 'ulong' ? 0n : 0; return false; } throw e; } };
  // ---------- statics ----------
  const ST = {};
  const nmath = f => (...a) => f(...a.map(Number));
  const bankers = (x, d) => { const m = Math.pow(10, d || 0); const y = x * m; const r = Math.round(y); const v = Math.abs(y % 1) === 0.5 ? 2 * Math.round(y / 2) : r; return (d ? +(v / m).toFixed(d) : v / m) ; };
  const round = (x, a, b) => { let d = 0, mode = 0; if(typeof a === 'number'){ if(b === undefined && false) {} d = a; mode = b || 0; } if(a === undefined) {} if(b === undefined && typeof a === 'number' && a >= 100) {} if(typeof b === 'number') mode = b; if(a !== undefined && typeof a === 'number' && b === undefined) mode = 0; if(mode === 1){ const m = Math.pow(10, d); const y = Math.abs(x) * m; return Math.sign(x) * Math.floor(y + 0.5 + 1e-9 * 0) / m; } if(mode === 2) return d ? Math.trunc(x * Math.pow(10, d)) / Math.pow(10, d) : Math.trunc(x); if(mode === 3) return Math.floor(x); if(mode === 4) return Math.ceil(x); return bankers(x, d); };
  ST.Math = {Pow: Math.pow, Sqrt: Math.sqrt, Sin: Math.sin, Cos: Math.cos, Tan: Math.tan, Asin: Math.asin, Acos: Math.acos, Atan: Math.atan, Atan2: Math.atan2, Sinh: Math.sinh, Cosh: Math.cosh, Tanh: Math.tanh, Exp: Math.exp, Log: (x, b) => b === undefined ? Math.log(x) : Math.log(x) / Math.log(b), Log10: Math.log10, Log2: Math.log2, Cbrt: Math.cbrt, Asinh: Math.asinh, Acosh: Math.acosh, Atanh: Math.atanh, IEEERemainder: (a, b) => a - b * bankers(a / b, 0), FusedMultiplyAdd: (a, b, c) => a * b + c, ScaleB: (x, n) => x * Math.pow(2, n), CopySign: (x, y) => Math.abs(x) * (y < 0 || Object.is(y, -0) ? -1 : 1),
    Sign: x => { if(x !== x) throw mkEx('ArithmeticException', 'Function does not accept floating point Not-a-Number values.'); return x > 0 ? 1 : x < 0 ? -1 : (typeof x === 'bigint' ? 0 : 0); }, Floor: Math.floor, Ceiling: Math.ceil, Truncate: Math.trunc, Round: round,
    Abs: x => { if(x === -2147483648) throw mkEx('OverflowException', 'Negating the minimum value of a twos complement number is invalid.'); return x < 0 ? -x : x; }, Max: (a, b) => a !== a || b !== b ? NaN : a > b ? a : b, Min: (a, b) => a !== a || b !== b ? NaN : a < b ? a : b, Clamp: (v, lo, hi) => { if(lo > hi) throw mkEx('ArgumentException', `${lo} cannot be greater than ${hi}.`); return v < lo ? lo : v > hi ? hi : v; },
    DivRem: (a, b) => { if(b === 0 || b === 0n) throw DBZ(); return typeof a === 'bigint' ? [a / b, a % b] : [Math.trunc(a / b), a % b]; }, BigMul: (a, b) => BigInt(a) * BigInt(b), IsNaN: Number.isNaN};
  const numTypes = ['int', 'long', 'short', 'byte', 'sbyte', 'uint', 'ulong', 'ushort', 'double', 'float', 'decimal'];
  for(const t of numTypes){ ST[t] = {Parse: s => parseNum(t, s), TryParse: tryP(t), IsNaN: Number.isNaN, IsInfinity: x => x === Infinity || x === -Infinity, IsPositiveInfinity: x => x === Infinity, IsNegativeInfinity: x => x === -Infinity, IsFinite: Number.isFinite, IsEvenInteger: x => x % 2 === 0 || x % 2n === 0n, IsOddInteger: x => x % 2 !== 0, IsPositive: x => x > 0, IsNegative: x => x < 0, Max: ST.Math.Max, Min: ST.Math.Min, Abs: ST.Math.Abs, CompareTo: cmp, Equals: eq, Sign: ST.Math.Sign}; }
  ST.bool = {Parse: s => { const t = (s || '').trim().toLowerCase(); if(t === 'true') return true; if(t === 'false') return false; throw mkEx('FormatException', `String '${s}' was not recognized as a valid Boolean.`); }, TryParse(s, r){ const t = (s || '').trim().toLowerCase(); r.v = t === 'true'; return t === 'true' || t === 'false'; }};
  const cc = (s, i) => i === undefined ? s : s[i];
  const cp = f => (s, i) => f(cc(s, i));
  ST.char = {IsDigit: cp(c => /^[0-9]$/.test(c) || /^\p{Nd}$/u.test(c)), IsLetter: cp(c => /^\p{L}$/u.test(c)), IsLetterOrDigit: cp(c => /^[\p{L}\p{Nd}]$/u.test(c)), IsUpper: cp(c => /^\p{Lu}$/u.test(c)), IsLower: cp(c => /^\p{Ll}$/u.test(c)), IsWhiteSpace: cp(c => /^\s$/.test(c)), IsPunctuation: cp(c => /^\p{P}$/u.test(c)), IsSymbol: cp(c => /^\p{S}$/u.test(c)), IsControl: cp(c => /^\p{Cc}$/u.test(c)), IsNumber: cp(c => /^\p{N}$/u.test(c)), IsAscii: cp(c => c.charCodeAt(0) < 128), IsSeparator: cp(c => /^\p{Z}$/u.test(c)), IsSurrogate: cp(c => /^[\ud800-\udfff]$/.test(c)), IsAsciiDigit: cp(c => /^[0-9]$/.test(c)), IsAsciiLetter: cp(c => /^[A-Za-z]$/.test(c)), IsAsciiLetterOrDigit: cp(c => /^[A-Za-z0-9]$/.test(c)), IsAsciiLetterUpper: cp(c => /^[A-Z]$/.test(c)), IsAsciiLetterLower: cp(c => /^[a-z]$/.test(c)), IsHexDigit: cp(c => /^[0-9a-fA-F]$/.test(c)),
    ToUpper: c => c.toUpperCase(), ToLower: c => c.toLowerCase(), ToUpperInvariant: c => c.toUpperCase(), ToLowerInvariant: c => c.toLowerCase(), Parse: s => { if(s.length !== 1) throw mkEx('FormatException', 'String must be exactly one character long.'); return s; }, TryParse(s, r){ r.v = s && s.length === 1 ? s : '\0'; return !!s && s.length === 1; }, GetNumericValue: c => /^\d$/.test(c) ? +c : -1, ToString: c => c, ConvertFromUtf32: n => String.fromCodePoint(n)};
  ST.string = {IsNullOrEmpty: s => s == null || s === '', IsNullOrWhiteSpace: s => s == null || /^\s*$/.test(s), Equals: (a, b, c) => ic(c) ? (a || '').toLowerCase() === (b || '').toLowerCase() : a === b, Join: (sep, items) => toA(items).map(str).join(sep), Format: (f, ...a) => fmt(f, a), Concat: (...a) => a.map(str).join(''), Copy: s => s, Intern: s => s,
    Compare: (a, b, x) => ic(x === true ? 1 : x) ? cmp((a || '').toLowerCase(), (b || '').toLowerCase()) : cmp(a, b), CompareOrdinal: (a, b) => ocmp(a, b),
    New: (a, b, c) => { if(a === undefined) return ''; if(Array.isArray(a)) return b === undefined ? a.join('') : a.slice(b, b + c).join(''); return a.repeat(b); }, Empty: ''};
  const bi = (x) => typeof x === 'bigint' ? x : BigInt(Math.trunc(Number(x)));
  const toInt = (t) => (x, base) => { if(typeof x === 'string'){ if(base && base !== 10){ const v = parseInt(x, base); if(v !== v) throw fmtErr(x); return t === 'long' || t === 'ulong' ? BigInt(v) : v; } return parseNum(t, x); } if(x == null) return t === 'long' || t === 'ulong' ? 0n : 0; if(typeof x === 'boolean') x = x ? 1 : 0; const isBig = t === 'long' || t === 'ulong'; let b; if(typeof x === 'bigint') b = x; else { if(x !== x || !isFinite(x)) throw ovf(t); b = BigInt(bankers(x, 0)); } const [lo, hi] = RNG[t]; if(b < BigInt(lo) || b > BigInt(hi)) throw ovf(t); return isBig ? b : Number(b); };
  ST.Convert = {ToInt32: toInt('int'), ToInt64: toInt('long'), ToInt16: toInt('short'), ToByte: toInt('byte'), ToSByte: toInt('sbyte'), ToUInt32: toInt('uint'), ToUInt64: toInt('ulong'), ToUInt16: toInt('ushort'), ToDouble: x => typeof x === 'string' ? parseNum('double', x) : Number(x), ToSingle: x => Math.fround(typeof x === 'string' ? parseNum('double', x) : Number(x)), ToDecimal: x => typeof x === 'string' ? parseNum('double', x) : Number(x),
    ToBoolean: x => typeof x === 'string' ? ST.bool.Parse(x) : !!(typeof x === 'bigint' ? x !== 0n : x), ToChar: x => typeof x === 'number' ? String.fromCharCode(x) : x, ToString: (x, b) => b && typeof x === 'number' ? x.toString(b) : str(x), ToBase64String: a => btoa(String.fromCharCode(...a)), FromBase64String: s => Array.from(atob(s), c => c.charCodeAt(0))};
  ST.Array = {Copy(a, b, c, d, e){ if(d === undefined){ for(let i = 0; i < c; i++) b[i] = a[i]; } else { const t = a.slice(b, b + e); for(let i = 0; i < e; i++) c[d + i] = t[i]; } }, Fill(a, v){ a.fill(v); }, Clear(a, i, n){ const z = typeof a[0] === 'number' ? 0 : typeof a[0] === 'boolean' ? false : typeof a[0] === 'bigint' ? 0n : null; if(i === undefined){ i = 0; n = a.length; } for(let k = i; k < i + n; k++) a[k] = z; }, Resize(r, n){ const a = r.v || []; const z = typeof a[0] === 'number' ? 0 : typeof a[0] === 'boolean' ? false : typeof a[0] === 'bigint' ? 0n : null; const b = a.slice(0, n); while(b.length < n) b.push(z); r.v = b; }, Empty: () => []};
  ST.Enum = {Parse(E, s, ic_){ const t = String(s).trim(); const parts = E.$flags ? t.split(',').map(x => x.trim()) : [t]; let v = 0; for(const p of parts){ let k = Object.keys(E.$items).find(k => ic_ === true ? k.toLowerCase() === p.toLowerCase() : k === p); if(k === undefined){ if(/^-?\d+$/.test(p)){ v |= +p; continue; } throw mkEx('ArgumentException', `Requested value '${s}' was not found.`); } v |= E.$items[k]; } return E.$flags ? v : v; }, TryParse(E, s, r){ try { r.v = ST.Enum.Parse(E, s); return true; } catch(e){ r.v = 0; return false; } }, GetValues: E => Object.values(E.$items), GetNames: E => Object.keys(E.$items), IsDefined: (E, v) => typeof v === 'string' ? v in E.$items : Object.values(E.$items).includes(v), ToObject: (E, v) => v, GetName: (E, v) => { const k = Object.keys(E.$items).find(k => E.$items[k] === v); return k === undefined ? null : k; }};
  ST.Environment = {Exit(c){ suppress = true; throw new ExitSignal(c); }, FailFast(m){ throw new Fault('Fatal error. ' + m, 134); }, GetCommandLineArgs: () => ['Program'], GetEnvironmentVariable: () => null};
  ST.DateTime = {Parse(s){ const d = new Date(s); if(isNaN(d)) throw fmtErr(s); return $DT.$w(d); }, TryParse(s, r){ const d = new Date(s); if(isNaN(d)){ r.v = $DT.min(); return false; } r.v = $DT.$w(d); return true; }, DaysInMonth: (y, m) => new Date(y, m, 0).getDate(), IsLeapYear: y => y % 4 === 0 && (y % 100 !== 0 || y % 400 === 0)};
  ST.TimeSpan = {FromSeconds: x => new $TS(x * 1000), FromMilliseconds: x => new $TS(x), FromMinutes: x => new $TS(x * 60000), FromHours: x => new $TS(x * 3600000), FromDays: x => new $TS(x * 86400000), FromTicks: x => new $TS(Number(x) / 10000)};
  const guid = () => { const h = n => Array.from({length: n}, () => Math.floor(Math.random() * 16).toString(16)).join(''); return h(8) + '-' + h(4) + '-4' + h(3) + '-' + '89ab'[Math.floor(Math.random() * 4)] + h(3) + '-' + h(12); };
  class $Guid extends $Obj { constructor(s){ super(); this.s = s; } ToString(){ return this.s; } Equals(o){ return o instanceof $Guid && o.s === this.s; } GetHashCode(){ return strHash(this.s); } }
  ST.Guid = {NewGuid: () => new $Guid(guid()), Parse: s => new $Guid(s), Empty: new $Guid('00000000-0000-0000-0000-000000000000')};
  ST.Task = {Delay(){}, Run: f => f(), WhenAll: a => Array.isArray(a) ? a : undefined, WhenAny: a => a[0], Yield(){}};
  ST.Thread = {Sleep(){}, CurrentThread: {ManagedThreadId: 1, Name: 'main'}};
  ST.GC = {Collect(){}, SuppressFinalize(){}, GetTotalMemory: () => 1048576n};
  ST.Stopwatch = {StartNew(){ const s = new L.$SW(); s.Start(); return s; }, GetTimestamp: () => BigInt(Math.floor(now() * 1e6))};
  ST.Enumerable = {Range: (s, c) => { if(c < 0) throw mkEx('ArgumentOutOfRangeException', "Specified argument was out of the range of valid values. (Parameter 'count')"); return Array.from({length: c}, (_, i) => s + i); }, Repeat: (x, n) => new Array(n).fill(x), Empty: () => []};
  ST.Regex = {IsMatch: (s, p, o) => new L.$Regex(p, o).IsMatch(s), Replace: (s, p, r, o) => new L.$Regex(p, o).Replace(s, r), Escape: s => s.replace(/[.*+?^${}()|[\]\\#\s]/g, '\\$&'), Match: (s, p, o) => new L.$Regex(p, o).Match(s), Matches: (s, p, o) => new L.$Regex(p, o).Matches(s), Split: (s, p) => new L.$Regex(p).Split(s)};
  const bgcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while(b){ [a, b] = [b, a % b]; } return a; };
  ST.BigInteger = {Parse: s => { if(!/^\s*[+-]?\d+\s*$/.test(s)) throw fmtErr(s); return BigInt(s.trim()); }, Pow: (b, e) => b ** BigInt(e), Abs: x => x < 0n ? -x : x, Max: (a, b) => a > b ? a : b, Min: (a, b) => a < b ? a : b, GreatestCommonDivisor: bgcd, ModPow: (b, e, m) => { let r = 1n; b %= m; while(e > 0n){ if(e & 1n) r = r * b % m; e >>= 1n; b = b * b % m; } return r; }, Multiply: (a, b) => a * b, Add: (a, b) => a + b, Subtract: (a, b) => a - b, Divide: (a, b) => { if(b === 0n) throw DBZ(); return a / b; }, Remainder: (a, b) => a % b, Negate: a => -a, Log: x => { const s = x.toString(); return Math.log(+s.slice(0, 15)) + (s.length - Math.min(15, s.length)) * Math.LN10; }};
  ST.Interlocked = {Increment: r => ++r.v, Decrement: r => --r.v, Add: (r, n) => r.v += n, Exchange: (r, n) => { const o = r.v; r.v = n; return o; }};
  ST.Path = {Combine: (...a) => a.join('/'), GetFileName: p => p.split('/').pop(), GetExtension: p => { const m = /\.[^./]*$/.exec(p); return m ? m[0] : ''; }};
  ST.File = {Exists: () => false}; ST.Debug = {Assert(){}, WriteLine(){}, Write(){}, Print(){}, Fail(){}}; ST.Monitor = {Enter(){}, Exit(){}}; ST.Volatile = {Read: r => r.v, Write(r, v){ r.v = v; }};
  ST.Parallel = {For(a, b, f){ for(let i = a; i < b; i++) f(i); }, ForEach(s, f){ for(const x of it(s)) f(x); }, Invoke(...a){ for(const f of a) f(); }}; ST.ThreadPool = {QueueUserWorkItem(f){ f(null); }};
  ST.Marshal = {SizeOf: () => 4}; ST.Nullable = {GetUnderlyingType: () => null}; ST.Activator = {CreateInstance: () => null}; ST.Process = {GetCurrentProcess: () => ({})}; ST.Buffer = {BlockCopy(){}}; ST.BitConverter = {ToString: a => a.map(b => b.toString(16).padStart(2, '0')).join('-').toUpperCase()}; ST.Comparer = {};
  ST.object = {ReferenceEquals: (a, b) => a === b, Equals: eq}; ST.Object = ST.object;
  ST.Random = {Shared: new L.$Rnd()};
  // ---------- Console ----------
  const readLineRaw = () => {
    if(inPos >= stdinText.length){ if(!eofFlag){ suppress = true; throw new NeedInput(); } return null; }
    let j = stdinText.indexOf('\n', inPos); let line;
    if(j < 0){ if(!eofFlag){ suppress = true; throw new NeedInput(); } line = stdinText.slice(inPos); inPos = stdinText.length; } else { line = stdinText.slice(inPos, j); inPos = j + 1; }
    return line.replace(/\r$/, '');
  };
  const Console = {ReadLine: () => readLineRaw(), Read(){ if(inPos >= stdinText.length){ if(!eofFlag){ suppress = true; throw new NeedInput(); } return -1; } const c = stdinText.charCodeAt(inPos++); return c; }, ReadKey(){ const c = Console.Read(); return {Key: 0, KeyChar: c < 0 ? '\0' : String.fromCharCode(c)}; }, Clear(){}, Beep(){}, SetCursorPosition(){}, ResetColor(){}, SetOut(){}, SetIn(){}, SetError(){}, OpenStandardInput(){ return {}; }, $dummy: {}};
  const wr = (stream, nl) => (...a) => { let s; if(!a.length) s = ''; else if(a.length > 1 && typeof a[0] === 'string') s = fmt(a[0], a.slice(1)); else s = Array.isArray(a[0]) && a[0].length && typeof a[0][0] === 'string' && a[0][0].length === 1 && false ? a[0].join('') : str(a[0]); write(stream, s + (nl ? '\n' : '')); };
  Console.Error = {WriteLine: wr(2, true), Write: wr(2, false), Flush(){}}; Console.Out = {WriteLine: wr(1, true), Write: wr(1, false), Flush(){}}; Console.In = {ReadLine: Console.ReadLine, Read: Console.Read, ReadToEnd(){ let r = '', l; while((l = readLineRaw()) !== null) r += l + '\n'; return r; }};
  ST.Console = Console; L.$ST = ST;
  L.$Program = undefined; L.$args = [];
  return {lib: L, output: () => chunks, outLen: () => outTotal, dropped: () => dropped, flush: () => { if(o.onOutput && pend.length){ o.onOutput(pend); pend = []; } },
    describeEx: e => `Unhandled exception. ${e.ToString()}\n   at Program.Main()`, restartClock: () => { deadline = Date.now() + timeoutMs; }, Exception};
}
function buildChunks(raw, marks){
  const dec = b => new TextDecoder().decode(Uint8Array.from(b, ch => ch.charCodeAt(0)));
  const out = []; let pos = 0, mi = 0;
  const push = (stream, bin) => { if(bin) out.push({stream, text: dec(bin)}); };
  marks = marks.slice().sort((a, b) => a.pos - b.pos);
  for(const c of raw){
    let t = c.t;
    while(mi < marks.length && marks[mi].pos <= pos + t.length){
      const cut = marks[mi].pos - pos; push(c.s, t.slice(0, cut)); out.push({stream: 3, text: marks[mi].text}); t = t.slice(cut); pos += cut; mi++;
    }
    push(c.s, t); pos += t.length;
  }
  while(mi < marks.length) out.push({stream: 3, text: marks[mi++].text});
  return out;
}
function run(comp, o){
  o = o || {};
  const rt = createRuntime(o); const names = Object.keys(rt.lib).filter(n => n !== '$Program');
  let code = 0, error = null, needInput = false; const t0 = Date.now();
  try {
    const fn = new Function('$rt', `const {${names.join(',')}} = $rt;\nreturn (function(){\n${comp.js}\n})();`);
    const r = fn(rt.lib); code = comp.mainRet === 'int' ? Number(r) | 0 : 0;
  } catch(e){
    if(e instanceof NeedInput) needInput = true;
    else if(e instanceof ExitSignal) code = e.code;
    else if(e instanceof rt.Exception){ error = rt.describeEx(e); code = 134; }
    else if(e && e.fault){ error = e.message; code = e.code; }
    else if(e instanceof RangeError) { error = /call stack/i.test(e.message) ? 'Stack overflow.\nAborted (core dumped)' : 'Unhandled exception. System.OutOfMemoryException: ' + e.message; code = 134; }
    else if(e instanceof TypeError) { error = 'Unhandled exception. System.NullReferenceException: Object reference not set to an instance of an object.\n   at Program.Main()'; code = 134; }
    else { error = 'Internal error: ' + (e && e.message); code = 1; }
  }
  rt.flush();
  const streamed = !!o.onOutput && rt.dropped();
  return {code, error, needInput, streamed, outLen: rt.outLen(), ms: Date.now() - t0, chunks: streamed ? [] : buildChunks(rt.output(), o.marks || [])};
}
// Shared by the Go and Rust front ends. Both build the generator's syntax tree directly.
const T_ = (k, line, o) => Object.assign({k, line: line || 1}, o);
const lit = (nt, v, line) => T_('lit', line, {nt, v});
const id = (n, line) => T_('id', line, {n, targs: null});
const mem = (o, n, line) => T_('mem', line, {o, n, targs: null});
const argl = es => es.map(e => ({e, name: null}));
const call = (f, args, line) => T_('call', line, {f, args: argl(args)});
const bin = (op, l, r, line) => T_('bin', line, {op, l, r});
const asg = (l, r, line, op) => T_('asg', line, {op: op || '=', l, r});
const exprS = (e, line) => T_('expr', line, {e});
const block = (b, line) => T_('block', line, {b});
const decl = (n, init, t, line) => T_('decl', line, {t: t || 'var', vars: [{n, init}]});
const newObj = (t, items, kind, line) => T_('new', line, {t, args: [], init: {k: 'init', kind, items, line}});
const native = (fn, args, ret, line, o) => T_('native', line, Object.assign({fn, args, ret}, o));
const pub = (...x) => new Set(['public', ...x]);
const method = (name, ret, params, body, mods, line) => T_('method', line, {name, tps: [], ret, params, mods, cons: {}, body});
const field = (n, t, init, mods, line) => T_('field', line, {t, vars: [{n, init}], mods});
const klass = (name, kind, members, line, mods) => T_('class', line, {kind, name, tps: [], bases: [], cons: {}, mods: mods || pub(), members, rec: null, attrs: []});

function lexC(src, ops){
  const T = []; let i = 0, line = 1, nl = false; const n = src.length;
  const push = (t, v, x) => { T.push(Object.assign({t, v, line, nl}, x)); nl = false; };
  const esc = () => { const c = src[i + 1]; i += 2; const m = {n: '\n', t: '\t', r: '\r', '0': '\0', '\\': '\\', '"': '"', "'": "'"}; if(!(c in m)) throw new CError(`unsupported escape \\${c}`, line); return m[c]; };
  while(i < n){
    const c = src[i];
    if(c === '\n'){ line++; nl = true; i++; continue; }
    if(/\s/.test(c)){ i++; continue; }
    if(src.startsWith('//', i)){ while(i < n && src[i] !== '\n') i++; continue; }
    if(src.startsWith('/*', i)){ const e = src.indexOf('*/', i + 2); const end = e < 0 ? n : e + 2; for(; i < end; i++) if(src[i] === '\n'){ line++; nl = true; } continue; }
    if(c === '"'){ i++; let s = ''; while(i < n && src[i] !== '"'){ if(src[i] === '\\') s += esc(); else { if(src[i] === '\n') line++; s += src[i++]; } } if(i++ >= n) throw new CError('unterminated string', line); push('str', s); continue; }
    if(c === '`'){ const e = src.indexOf('`', i + 1); if(e < 0) throw new CError('unterminated string', line); const s = src.slice(i + 1, e); push('str', s); line += s.split('\n').length - 1; i = e + 1; continue; }
    if(c === "'"){ i++; const s = src[i] === '\\' ? esc() : src[i++]; if(src[i++] !== "'") throw new CError('bad character literal (lifetimes and labels are not supported)', line); push('chr', s); continue; }
    let m;
    if((m = /^(0[xX][0-9a-fA-F_]+|0[bB][01_]+|\d[\d_]*(\.\d[\d_]*)?([eE][+-]?\d+)?)/.exec(src.slice(i, i + 80)))){
      i += m[0].length; const s = m[0].replace(/_/g, ''); const flt = !/^0[xXbB]/.test(s) && /[.eE]/.test(s);
      const suf = /^([iu](8|16|32|64|size)|f32|f64)/.exec(src.slice(i, i + 5)); if(suf) i += suf[0].length;
      push('num', flt ? parseFloat(s) : BigInt(s), {flt: flt || !!(suf && suf[0][0] === 'f'), suf: suf && suf[0]}); continue;
    }
    if((m = /^[A-Za-z_][A-Za-z0-9_]*/.exec(src.slice(i, i + 200)))){ i += m[0].length; push('id', m[0]); continue; }
    const op = ops.find(o => src.startsWith(o, i));
    if(!op) throw new CError(`unexpected character '${c}'`, line);
    i += op.length; push('op', op);
  }
  T.push({t: 'eof', v: '<end of file>', line, nl: true});
  return T;
}

class BaseParser {
  constructor(toks){ this.t = toks; this.p = 0; this.tmpN = 0; this.sc = [new Map()]; this.used = new Set(); }
  get cur(){ return this.t[this.p]; }
  pk(o){ return this.t[Math.min(this.p + o, this.t.length - 1)]; }
  isv(v, o){ const k = this.pk(o || 0); return (k.t === 'op' || k.t === 'id') && k.v === v; }
  eat(v){ if(this.isv(v)){ this.p++; return true; } return false; }
  err(m){ throw new CError(m, this.cur.line); }
  exp(v){ if(!this.eat(v)) this.err(`expected '${v}', found '${this.cur.v}'`); }
  id(){ const k = this.cur; if(k.t !== 'id') this.err(`expected a name, found '${k.v}'`); this.p++; return k.v; }
  tmp(){ return '_tmp' + (++this.tmpN); }
  // The generator follows C# (no shadowing), so every re-declared local gets a fresh name.
  newFn(){ this.sc = [new Map()]; this.used = new Set(); }
  push(){ this.sc.push(new Map()); }
  pop(){ this.sc.pop(); }
  def(n){ if(n === '_') return this.tmp(); let u = n, i = 1; while(this.used.has(u)) u = n + '__' + (++i); this.used.add(u); this.sc[this.sc.length - 1].set(n, u); return u; }
  ref(n){ for(let i = this.sc.length - 1; i >= 0; i--){ const v = this.sc[i].get(n); if(v !== undefined) return v; } return null; }
}

// Generator hooks for the few things that need the operand's type.
const ex0 = Gen.prototype.ex, stmt0 = Gen.prototype.stmt;
const sizeProp = t => t === 'string' || isArr(t) ? 'Length' : 'Count';
Gen.prototype.ex = function(n, hint, st){
  if(n.k === 'len'){ const r = this.ex(n.x); return {c: `${r.c}.length`, t: 'int'}; }
  if(n.k === 'native'){
    const rs = n.args.map((a, i) => this.ex(a, n.hints && n.hints[i]));
    const codes = rs.map(r => this.isEnumT(r.t) ? this.toStr(r) : r.c);
    const types = rs.map(r => this.isEnumT(r.t) ? 'enum' : r.t);
    const ret = n.ret === '$same' ? types[0] : n.ret;
    return {c: `${n.fn}(${(n.typed ? [JSON.stringify(types), ...codes] : codes).join(', ')})`, t: ret};
  }
  if(n.k === 'slice'){
    const o = this.ex(n.o); const a = n.a ? this.ex(n.a, 'int').c : '0'; const b = n.b ? this.ex(n.b, 'int').c : null;
    return {c: `${o.c}.slice(${a}${b === null ? '' : ', ' + b})`, t: o.t};
  }
  if(n.k === 'idx' && this.zeroMaps){ // Go: reading a missing key gives the zero value
    const o = this.ex(n.o);
    if(/^(Sorted)?Dictionary</.test(o.t)){
      const vt = gp(o.t).a[1];
      const z = vt === 'string' ? lit('string', '', n.line) : vt.startsWith('List<') ? newObj(vt, [], 'coll', n.line) : T_('def', n.line, {t: vt});
      return ex0.call(this, call(mem(n.o, 'GetValueOrDefault', n.line), [n.args[0], z], n.line), hint, st);
    }
  }
  return ex0.call(this, n, hint, st);
};
Gen.prototype.stmt = function(n){
  if(n.k !== 'gorange') return stmt0.call(this, n);
  const t = this.ex(n.e).t; const L = n.line;
  const src = '_r' + L + '_' + n.uid, i = '_i' + L + '_' + n.uid;
  const pre = [], body = [];
  if(/^(Sorted)?Dictionary</.test(t)){
    const kv = '_kv' + n.uid;
    if(n.key) body.push(decl(n.key, mem(id(kv, L), 'Key', L), null, L));
    if(n.val) body.push(decl(n.val, mem(id(kv, L), 'Value', L), null, L));
    return stmt0.call(this, T_('foreach', L, {t: 'var', name: kv, names: null, e: n.e, body: block(body.concat(n.body.b), L)}));
  }
  const isInt = t === 'int';
  pre.push(decl(src, n.e, null, L));
  if(n.key) body.push(decl(n.key, id(i, L), null, L));
  if(n.val) body.push(decl(n.val, T_('idx', L, {o: id(src, L), args: [id(i, L)]}), null, L));
  const len = isInt ? id(src, L) : mem(id(src, L), sizeProp(t), L);
  const loop = T_('for', L, {init: [decl(i, lit('int', 0n, L), 'int', L)], c: bin('<', id(i, L), len, L), upd: [T_('post', L, {op: '++', x: id(i, L)})], body: block(body.concat(n.body.b), L)});
  return stmt0.call(this, block(pre.concat(loop), L));
};
// Runs a front end's tree through the generator. `prelude` is the language's runtime helpers.
function emit(holderName, members, types, prelude, setup, o){
  const holder = klass(holderName, 'class', members.concat(types), 1, pub('static'));
  const g = new Gen(); g.o = o || {}; Object.assign(g, setup);
  const js = g.emitProgram({decls: [holder], stmts: []});
  return {js: prelude + js, mainRet: g.mainRet};
}
// Go front end: lexer settings + parser. Output is the shared syntax tree (no intermediate source).
const GO_OPS = ['&^=', '<<=', '>>=', '...', ':=', '==', '!=', '<=', '>=', '&&', '||', '++', '--', '+=', '-=', '*=', '/=', '%=', '&=', '|=', '^=', '<<', '>>', '<-', '&^', ...'+-*/%&|^!<>=(){}[],;.:'];
const GO_TYPES = {int: 'int', int8: 'sbyte', int16: 'short', int32: 'int', int64: 'long', uint: 'uint', uint8: 'byte', uint16: 'ushort', uint32: 'uint', uint64: 'ulong', float32: 'float', float64: 'double', bool: 'bool', string: 'string', byte: 'byte', rune: 'int', any: 'object'};
const GO_PREC = {'||': 1, '&&': 2, '==': 3, '!=': 3, '<': 3, '<=': 3, '>': 3, '>=': 3, '+': 4, '-': 4, '|': 4, '^': 4, '*': 5, '/': 5, '%': 5, '<<': 5, '>>': 5, '&': 5};
class GoParser extends BaseParser {
  constructor(toks){
    super(toks); this.structs = new Map(); this.ifaces = new Map(); this.globals = new Set(); this.ptr = new Set(); this.noLit = false; this.recv = null; this.uidN = 0;
    for(let i = 0; i < toks.length - 2; i++){
      if(toks[i].v === 'type' && toks[i + 1].t === 'id') (toks[i + 2].v === 'struct' ? this.structs : this.ifaces).set(toks[i + 1].v, {fields: [], methods: []});
      // a type used through a pointer needs reference semantics
      if(toks[i].v === '*' && toks[i + 1].t === 'id' && /^[(\[*,]|^\)/.test(toks[i - 1] ? toks[i - 1].v : '') === false && i > 1 && toks[i - 1].t === 'id') this.ptr.add(toks[i + 1].v);
      if((toks[i].v === '*' && ['(', ',', ']', ')'].includes(toks[i - 1] && toks[i - 1].v)) || toks[i].v === '&') this.ptr.add(toks[i + 1].v);
    }
  }
  semi(){ while(this.eat(';')); }
  type(){
    const k = this.cur;
    if(this.eat('*')) return this.type();
    if(this.eat('[')){ if(!this.isv(']')) this.expr(); this.exp(']'); return 'List<' + this.type() + '>'; }
    if(this.eat('(')){ const l = []; while(!this.isv(')')){ l.push(this.type()); this.eat(','); } this.exp(')'); return l.length === 1 ? l[0] : '(' + l.join(',') + ')'; }
    if(k.v === 'map'){ this.p++; this.exp('['); const a = this.type(); this.exp(']'); return `Dictionary<${a},${this.type()}>`; }
    if(k.v === 'func'){ this.p++; this.exp('('); const ps = []; while(!this.isv(')')){ ps.push(this.type()); this.eat(','); } this.exp(')'); const r = this.isTypeHere() ? this.type() : 'void'; return 'Func<' + ps.concat(r).join(',') + '>'; }
    if(k.v === 'chan') this.err('channels are not supported');
    const n = this.id(); if(n === 'error') this.err('the error type is not supported');
    return GO_TYPES[n] || n;
  }
  isTypeHere(){ const k = this.cur; return !k.nl && (k.t === 'id' || k.v === '*' || k.v === '[' || k.v === '('); }
  zero(t, line){
    if(t === 'string') return lit('string', '', line);
    if(t === 'bool') return lit('bool', false, line);
    if(t.startsWith('List<') || t.startsWith('Dictionary<')) return newObj(t, [], t.startsWith('L') ? 'coll' : 'obj', line);
    if(this.structs.has(t)) return T_('new', line, {t, args: [], init: null});
    return T_('def', line, {t});
  }
  program(){
    const members = [], types = [], methods = new Map(); this.semi();
    if(this.eat('package')) this.id(); this.semi();
    while(this.eat('import')){ if(this.eat('(')){ while(!this.eat(')')){ this.p++; this.semi(); } } else this.p++; this.semi(); }
    while(this.cur.t !== 'eof'){
      const line = this.cur.line;
      if(this.eat('func')){
        this.newFn(); this.recv = null;
        if(this.eat('(')){
          const rn = this.id(); this.eat('*'); const rt = this.id(); this.exp(')'); this.recv = rn;
          if(!methods.has(rt)) methods.set(rt, []);
          methods.get(rt).push(this.func(line, false));
        } else members.push(this.func(line, true));
      }
      else if(this.eat('type')){
        const name = this.id();
        if(this.eat('struct')){
          this.exp('{'); this.semi(); const info = this.structs.get(name) || {fields: []};
          while(!this.eat('}')){ const ns = [this.id()]; while(this.eat(',')) ns.push(this.id()); const t = this.type(); ns.forEach(n => info.fields.push({n, t})); this.semi(); }
          types.push({name, info, line});
        } else if(this.eat('interface')){
          this.exp('{'); this.semi(); const ms = [];
          while(!this.eat('}')){ const mn = this.id(); const ps = this.params(); const ret = this.result(); ms.push(T_('method', line, {name: mn, tps: [], ret, params: ps, mods: pub(), cons: {}})); this.semi(); }
          this.ifaces.get(name).methods = ms.map(m => m.name); types.push({name, iface: ms, line});
        } else this.err('only struct and interface type declarations are supported');
      }
      else if(this.isv('var') || this.isv('const')){
        for(const d of this.varDecl(true)) members.push(field(d.n, d.t, d.init, pub('static'), line));
      }
      else this.err(`unexpected '${this.cur.v}' at top level`);
      this.semi();
    }
    const out = types.map(ty => {
      if(ty.iface) return klass(ty.name, 'interface', ty.iface, ty.line);
      const ms = methods.get(ty.name) || []; const have = new Set(ms.map(m => m.name));
      const c = klass(ty.name, this.ptr.has(ty.name) ? 'class' : 'struct', ty.info.fields.map(f => field(f.n, f.t, this.zero(f.t, ty.line), pub(), ty.line)).concat(ms), ty.line);
      for(const [n, i] of this.ifaces) if(i.methods.length && i.methods.every(m => have.has(m))) c.bases.push(n);
      return c;
    });
    return {members, types: out};
  }
  params(){
    this.exp('('); const ps = []; let pending = [];
    while(!this.isv(')')){
      const n = this.id();
      if(this.isv(',')){ this.p++; pending.push(n); continue; }
      const variadic = this.eat('...'); let t = this.type(); if(variadic) t = t + '[]';
      pending.concat(n).forEach(x => ps.push({n: this.def(x), t, mod: variadic ? 'params' : null, def: null, isThis: false})); pending = [];
      if(!this.eat(',')) break;
    }
    this.exp(')'); return ps;
  }
  result(){ return !this.isv('{') && this.isTypeHere() ? this.type() : 'void'; }
  func(line, isStatic){
    let name = this.id(); if(name === 'main' && isStatic) name = 'Main';
    if(this.isv('[')) this.err('generics are not supported');
    const ps = this.params(); const ret = this.result();
    return method(name, ret, ps, this.block(), isStatic ? pub('static') : pub(), line);
  }
  block(){
    const line = this.cur.line; this.exp('{'); this.push(); const b = []; this.semi();
    while(!this.eat('}')){ b.push(...[].concat(this.stmt())); this.semi(); }
    this.pop(); return block(b, line);
  }
  varDecl(global){
    const isConst = this.id() === 'const'; const out = []; let iota = 0, last = null;
    const one = () => {
      const line = this.cur.line; const ns = [this.id()]; while(this.eat(',')) ns.push(this.id());
      let t = null; if(!this.isv('=') && this.isTypeHere()) t = this.type();
      let vals = []; const start = this.p;
      if(this.eat('=')){ last = start; this.iota = iota; do vals.push(this.expr()); while(this.eat(',')); }
      else if(isConst && last !== null){ const save = this.p; this.p = last + 1; this.iota = iota; vals = [this.expr()]; this.p = save; }
      ns.forEach((n, i) => {
        const init = vals[i] || this.zero(t, line);
        const vt = t || (global ? this.guess(init) : null);
        out.push({n: global ? n : this.def(n), t: vt || 'var', init, line});
        if(global) this.globals.add(n);
      });
      iota++;
    };
    if(this.eat('(')){ this.semi(); while(!this.eat(')')){ one(); this.semi(); } } else one();
    this.iota = undefined; return out;
  }
  guess(e){
    if(e.k === 'lit') return e.nt;
    if(e.k === 'new') return e.t;
    if(e.k === 'bin' || e.k === 'paren') return this.guess(e.l || e.x);
    this.err('package-level variables need an explicit type here');
  }
  simple(){ // assignment, short declaration, ++/--, or expression
    const line = this.cur.line; const lhs = [this.expr()]; while(this.eat(',')) lhs.push(this.expr(lhs));
    const op = this.cur.v;
    if(op === ':='){
      this.p++;
      if(this.isv('range')) return {range: true, names: lhs.map(e => e.raw)};
      const rhs = [this.expr()]; while(this.eat(',')) rhs.push(this.expr());
      if(lhs.length === 1) return decl(this.def(lhs[0].raw), rhs[0], null, line);
      const fresh = lhs.map(e => e.raw !== '_' && !this.sc[this.sc.length - 1].has(e.raw));
      if(rhs.length === 1){
        const tmp = lhs.map(() => this.tmp());
        const out = [T_('decon', line, {names: tmp, init: rhs[0], isDecl: true})];
        lhs.forEach((e, i) => { if(e.raw === '_') return; out.push(fresh[i] ? decl(this.def(e.raw), id(tmp[i], line), null, line) : exprS(asg(id(this.ref(e.raw), line), id(tmp[i], line), line), line)); });
        return out;
      }
      return lhs.map((e, i) => decl(this.def(e.raw), rhs[i], null, line));
    }
    if(op === '=' || /^([-+*\/%&|^]|<<|>>)=$/.test(op)){
      this.p++; const rhs = [this.expr()]; while(this.eat(',')) rhs.push(this.expr());
      if(op !== '=') return exprS(asg(lhs[0], lhs[0].k === 'idx' ? bin(op.slice(0, -1), lhs[0], rhs[0], line) : rhs[0], line, lhs[0].k === 'idx' ? '=' : op), line);
      if(lhs.length === 1){
        const r = rhs[0];
        if(r.append && r.append.k === 'id' && lhs[0].k === 'id' && r.append.n === lhs[0].n) return r.items.map(x => exprS(call(mem(lhs[0], r.spread ? 'AddRange' : 'Add', line), [x], line), line));
        return exprS(lhs[0].raw === '_' ? asg(id(this.def('_'), line), r, line) : asg(lhs[0], r, line), line);
      }
      const tmp = lhs.map(() => this.tmp());
      const first = rhs.length === 1 ? [T_('decon', line, {names: tmp, init: rhs[0], isDecl: true})] : rhs.map((r, i) => decl(tmp[i], r, null, line));
      return first.concat(lhs.map((e, i) => e.raw === '_' ? [] : [exprS(asg(e, id(tmp[i], line), line), line)]).flat());
    }
    if(op === '++' || op === '--'){
      this.p++; const x = lhs[0];
      if(x.k === 'idx') return exprS(asg(x, bin(op[0], x, lit('int', 1n, line), line), line), line);
      return exprS(T_('post', line, {op, x}), line);
    }
    return exprS(lhs[0], line);
  }
  stmt(){
    const line = this.cur.line;
    if(this.isv('{')) return this.block();
    if(this.isv('var') || this.isv('const')) return this.varDecl(false).map(d => decl(d.n, d.init, d.t, d.line));
    if(this.eat('return')){
      if(this.isv(';') || this.isv('}') || this.cur.nl) return T_('return', line, {e: null});
      const es = [this.expr()]; while(this.eat(',')) es.push(this.expr());
      return T_('return', line, {e: es.length === 1 ? es[0] : T_('tuple', line, {items: es.map(e => ({name: null, e}))})});
    }
    if(this.eat('break')) return T_('break', line);
    if(this.eat('continue')) return T_('continue', line);
    if(this.isv('go') || this.isv('defer') || this.isv('select') || this.isv('goto')) this.err(`'${this.cur.v}' is not supported`);
    if(this.eat('if')) return this.ifStmt(line);
    if(this.eat('for')) return this.forStmt(line);
    if(this.eat('switch')) return this.switchStmt(line);
    return this.simple();
  }
  header(f){ const s = this.noLit; this.noLit = true; const r = f(); this.noLit = s; return r; }
  ifStmt(line){
    this.push(); let init = null;
    let c = this.header(() => this.simple());
    if(this.eat(';')){ init = c; c = this.header(() => this.simple()); }
    const a = this.block(); let b = null;
    if(this.eat('else')) b = this.isv('if') ? (this.p++, this.ifStmt(line)) : this.block();
    this.pop(); const node = T_('if', line, {c: c.e, a, b});
    return init ? block([].concat(init, node), line) : node;
  }
  forStmt(line){
    this.push(); let init = null, c = null, post = null;
    if(this.eat('range')){ const e = this.header(() => this.expr()); const body = this.block(); this.pop(); return T_('gorange', line, {e, key: null, val: null, body, uid: ++this.uidN}); }
    if(!this.isv('{')){
      let first = this.isv(';') ? null : this.header(() => this.simple());
      if(first && first.range){
        this.exp('range'); const e = this.header(() => this.expr());
        const [key, val] = first.names.map(n => n === '_' ? null : this.def(n));
        const body = this.block(); this.pop(); return T_('gorange', line, {e, key, val: val || null, body, uid: ++this.uidN});
      }
      if(this.eat(';')){
        init = first; c = this.isv(';') ? null : this.header(() => this.expr()); this.exp(';');
        post = this.isv('{') ? null : this.header(() => this.simple());
      } else c = first.e;
    }
    const body = this.block(); this.pop();
    return T_('for', line, {init: init ? [init] : [], c, upd: post ? [post.e] : [], body});
  }
  switchStmt(line){
    this.push(); const pre = []; let tag = null;
    if(!this.isv('{')){ const s = this.header(() => this.simple()); if(this.eat(';')){ pre.push(s); if(!this.isv('{')) tag = this.header(() => this.expr()); } else tag = s.e; }
    if(tag){ const t = this.tmp(); pre.push(decl(t, tag, null, line)); tag = id(t, line); }
    this.exp('{'); this.semi(); const cases = []; let def = null;
    while(!this.eat('}')){
      let cond = null;
      if(this.eat('default')){} else { this.exp('case'); do { const e = this.header(() => this.expr()); const one = tag ? bin('==', tag, e, line) : e; cond = cond ? bin('||', cond, one, line) : one; } while(this.eat(',')); }
      this.exp(':'); this.push(); const b = []; this.semi();
      while(!this.isv('case') && !this.isv('default') && !this.isv('}')){ if(this.isv('fallthrough') || this.isv('break')) this.err(`'${this.cur.v}' inside switch is not supported`); b.push(...[].concat(this.stmt())); this.semi(); }
      this.pop(); if(cond) cases.push({cond, b: block(b, line)}); else def = block(b, line);
    }
    this.pop();
    let chain = def;
    for(let i = cases.length - 1; i >= 0; i--) chain = T_('if', line, {c: cases[i].cond, a: cases[i].b, b: chain});
    return block(pre.concat(chain || []), line);
  }
  expr(){ return this.binary(1); }
  binary(min){
    let l = this.unary();
    for(;;){
      const k = this.cur; const p = k.t === 'op' ? GO_PREC[k.v] : undefined;
      if(p === undefined || p < min) return l;
      this.p++; l = bin(k.v, l, this.binary(p + 1), k.line);
    }
  }
  unary(){
    const k = this.cur;
    if(this.eat('!') || this.eat('-') || this.eat('+')) return T_('un', k.line, {op: k.v, x: this.unary()});
    if(this.eat('^')) return T_('un', k.line, {op: '~', x: this.unary()});
    if(this.eat('&') || this.eat('*')) return this.unary();
    return this.postfix(this.primary());
  }
  args(){ this.exp('('); const a = []; while(!this.isv(')')){ a.push(this.expr()); if(this.eat('...')) a.spread = true; if(!this.eat(',')) break; this.semi(); } this.exp(')'); return a; }
  composite(t, line){
    this.exp('{'); this.semi(); const items = []; const saved = this.noLit; this.noLit = false;
    const isMap = t.startsWith('Dictionary<'), info = this.structs.get(t);
    const elem = isMap ? gp(t).a[1] : t.startsWith('List<') ? gp(t).a[0] : null;
    const value = () => this.isv('{') ? this.composite(elem, line) : this.expr();
    while(!this.eat('}')){
      if(info && this.pk(1).v === ':'){ const n = this.id(); this.p++; items.push({n, e: this.expr()}); }
      else if(isMap){ const key = this.expr(); this.exp(':'); items.push({args: [key, value()]}); }
      else if(info){ const f = info.fields[items.length]; if(!f) this.err('too many values in struct literal'); items.push({n: f.n, e: this.expr()}); }
      else items.push({e: value()});
      this.eat(','); this.semi();
    }
    this.noLit = saved;
    return newObj(t, items, info ? 'obj' : 'coll', line);
  }
  primary(){
    const k = this.cur, line = k.line;
    if(k.t === 'num'){ this.p++; return lit(k.flt ? 'double' : 'int', k.v, line); }
    if(k.t === 'str'){ this.p++; return lit('string', k.v, line); }
    if(k.t === 'chr'){ this.p++; return lit('int', BigInt(k.v.codePointAt(0)), line); }
    if(k.v === '('){ this.p++; const s = this.noLit; this.noLit = false; const e = this.expr(); this.noLit = s; this.exp(')'); return T_('paren', line, {x: e}); }
    if(k.v === '[' || k.v === 'map'){ const t = this.type(); if(this.isv('(')) return T_('cast', line, {t, x: this.args()[0]}); return this.composite(t, line); }
    if(k.v === 'func'){ this.p++; this.push(); const ps = this.params(); this.result(); const b = this.block(); this.pop(); return T_('lambda', line, {params: ps.map(p => ({n: p.n, t: p.t})), block: b}); }
    const name = this.id();
    if(name === 'true' || name === 'false') return lit('bool', name === 'true', line);
    if(name === 'iota' && this.iota !== undefined) return lit('int', BigInt(this.iota), line);
    if(name === 'nil') return lit('null', null, line);
    const local = this.ref(name);
    if(local !== null) return Object.assign(id(local, line), {raw: name});
    if(name === this.recv) return Object.assign(T_('this', line), {raw: name});
    if(this.structs.has(name) && this.isv('{') && !this.noLit) return this.composite(name, line);
    if(this.isv('(')){
      if(name in GO_TYPES){ const x = this.args()[0]; const t = GO_TYPES[name]; return t === 'string' ? native('$go.str', [x], 'string', line, {typed: true}) : T_('cast', line, {t, x}); }
      if(name === 'len'){ const [x] = this.args(); return T_('len', line, {x}); }
      if(name === 'append'){ const a = this.args(); const items = a.slice(1); const spread = !!a.spread; return native('$go.append' + (spread ? 'All' : ''), a, '$same', line, {append: a[0], items, spread}); }
      if(name === 'make'){ this.exp('('); const t = this.type(); let n = null; if(this.eat(',')) n = this.expr(); if(this.eat(',')) this.expr(); this.exp(')');
        if(t.startsWith('Dictionary<') || !n) return this.zero(t, line);
        const range = call(mem(id('Enumerable', line), 'Range', line), [lit('int', 0n, line), n], line);
        const zeroFn = T_('lambda', line, {params: [{n: this.tmp(), t: null}], expr: this.zero(gp(t).a[0], line)});
        return call(mem(call(mem(range, 'Select', line), [zeroFn], line), 'ToList', line), [], line); }
      if(name === 'println' || name === 'print') return native('$go.' + (name === 'println' ? 'Println' : 'Print'), this.args(), 'void', line, {typed: true});
      if(name === 'delete'){ const [m, key] = this.args(); return call(mem(m, 'Remove', line), [key], line); }
      if(name === 'panic'){ const a = this.args(); return native('$go.panic', a, 'void', line); }
      if(name === 'min' || name === 'max'){ const a = this.args(); return a.reduce((x, y) => call(mem(id('Math', line), name === 'min' ? 'Min' : 'Max', line), [x, y], line)); }
    }
    return Object.assign(id(name === 'main' ? 'Main' : name, line), {raw: name});
  }
  pkg(p, fn, line){
    if(p === 'fmt' && (fn === 'Scan' || fn === 'Scanln')){
      this.exp('('); const t = []; while(!this.isv(')')){ this.exp('&'); t.push(this.postfix(this.primary())); if(!this.eat(',')) break; } this.exp(')');
      return t.map(x => asg(x, native('$go.scan', [x], '$same', line, {typed: true}), line)).reduce((a, b) => native('$go.seq', [a, b], 'void', line));
    }
    const a = this.args();
    if(p === 'fmt' && ['Println', 'Print', 'Printf', 'Sprintf', 'Sprint', 'Sprintln'].includes(fn)) return native('$go.' + fn, a, fn[0] === 'S' ? 'string' : 'void', line, {typed: true});
    if(p === 'math') return call(mem(id('Math', line), fn, line), a, line);
    if(p === 'strconv' && fn === 'Itoa') return native('$go.str10', a, 'string', line);
    if(p === 'strings'){
      const m = {ToUpper: 'ToUpper', ToLower: 'ToLower', Contains: 'Contains', HasPrefix: 'StartsWith', HasSuffix: 'EndsWith', TrimSpace: 'Trim', Index: 'IndexOf', ReplaceAll: 'Replace'};
      if(m[fn]) return call(mem(a[0], m[fn], line), a.slice(1), line);
      if(fn === 'Repeat') return native('$go.repeat', a, 'string', line);
      if(fn === 'Split') return native('$go.split', a, 'List<string>', line);
      if(fn === 'Fields') return native('$go.fields', a, 'List<string>', line);
      if(fn === 'Join') return native('$go.join', a, 'string', line);
    }
    this.err(`${p}.${fn} is not supported`);
  }
  postfix(e){
    for(;;){
      const k = this.cur, line = k.line;
      if(this.eat('.')){
        const n = this.id();
        if(e.k === 'id' && ['fmt', 'math', 'strings', 'strconv', 'os', 'sort', 'time', 'bufio', 'errors', 'sync'].includes(e.n)) e = this.pkg(e.n, n, line);
        else e = mem(e, n, line);
      }
      else if(k.v === '(' && !k.nl){ const a = this.args(); if(a.spread) a[a.length - 1] = call(mem(a[a.length - 1], 'ToArray', line), [], line); e = call(e, a, line); }
      else if(k.v === '[' && !k.nl){
        this.p++; let a = this.isv(':') ? null : this.expr();
        if(this.eat(':')){ const b = this.isv(']') ? null : this.expr(); this.exp(']'); e = T_('slice', line, {o: e, a, b}); }
        else { this.exp(']'); e = T_('idx', line, {o: e, args: [a]}); }
      }
      else return e;
    }
  }
}
const GO_PRELUDE = `const $go = (() => {
  const show = v => v === null || v === undefined ? '<nil>' : typeof v !== 'object' ? String(v) : Array.isArray(v) ? '[' + v.map(show).join(' ') + ']' : v instanceof Map ? 'map[' + [...v].map(([k, x]) => show(k) + ':' + show(x)).join(' ') + ']' : '{' + Object.values(v).map(show).join(' ') + '}';
  const fmt = (f, a) => { let i = 0; return f.replace(/%([-+0]*)(\\d*)(?:\\.(\\d+))?([%a-zA-Z])/g, (m, fl, w, p, c) => {
    if(c === '%') return '%'; const v = a[i++]; let s = c === 'f' ? Number(v).toFixed(p === undefined ? 6 : +p) : c === 'q' ? JSON.stringify(v) : c === 'c' ? String.fromCodePoint(Number(v)) : c === 'T' ? typeof v : show(v);
    if(fl.includes('+') && 'df'.includes(c) && v >= 0) s = '+' + s;
    return fl.includes('-') ? s.padEnd(+w) : s.padStart(+w, fl.includes('0') ? '0' : ' '); }); };
  const line = a => a.map(show).join(' ');
  const cat = (t, a) => a.map((v, i) => (i && t[i] !== 'string' && t[i - 1] !== 'string' ? ' ' : '') + show(v)).join('');
  let words = [];
  return {
    Println: (t, ...a) => $w(line(a) + '\\n'), Print: (t, ...a) => $w(cat(t, a)), Printf: (t, f, ...a) => $w(fmt(f, a)),
    Sprintf: (t, f, ...a) => fmt(f, a), Sprint: (t, ...a) => cat(t, a), Sprintln: (t, ...a) => line(a) + '\\n',
    str: (t, v) => t[0] === 'string' ? v : Array.isArray(v) ? v.join('') : String.fromCodePoint(Number(v)), str10: v => String(v),
    append: (s, ...x) => s.concat(x), appendAll: (s, x) => s.concat(x), seq: () => {},
    repeat: (s, n) => s.repeat(n), split: (s, d) => s.split(d), fields: s => s.split(/\\s+/).filter(Boolean), join: (a, d) => a.join(d),
    scan: (t, old) => { while(!words.length){ const l = $ST.Console.ReadLine(); if(l === null) return old; words = l.split(/\\s+/).filter(Boolean); } const w = words.shift(); if(t[0] === 'string') return w; const n = Number(w); if(Number.isNaN(n)) return old; return t[0] === 'long' || t[0] === 'ulong' ? BigInt(w) : n; },
    panic: m => { throw {fault: true, code: 2, message: 'panic: ' + show(m)}; },
  };
})();
`;
function compileGo(src, o){
  const P = new GoParser(lexC(src, GO_OPS)); const {members, types} = P.program();
  return emit('GoMain', members, types, GO_PRELUDE, {zeroMaps: true}, o);
}
// Error wording in Go terms instead of the generator's C# terms.
const NAMES = {'int': 'int', 'long': 'int64', 'short': 'int16', 'sbyte': 'int8', 'byte': 'uint8', 'uint': 'uint32', 'ulong': 'uint64', 'ushort': 'uint16', 'float': 'float32', 'double': 'float64', 'bool': 'bool', 'string': 'string', 'object': 'any'};
const message = m => m.replace(/^CS\d{4}: /, '').replace(/'[^']*'/g, q => /^'[\w<>,?\[\] ]+'$/.test(q) ? q.replace(/\b\w+\b/g, w => Object.hasOwn(NAMES, w) ? NAMES[w] : w) : q);
function compile(src, o){
  try { return compileGo(src, o); } catch(e){ if(e instanceof CError) e.message = message(e.message); throw e; }
}
function execute(comp, o){
  const r = run(comp, o);
  if(r.error && r.error.startsWith('Unhandled exception.')){ r.error = 'panic: ' + r.error.split('\n')[0].replace(/^Unhandled exception\. System\.(\w+\.)*\w+: /, ''); r.code = 2; }
  return r;
}
return {compile, run: execute, CError};})();
if(typeof module!=='undefined') module.exports = CC;