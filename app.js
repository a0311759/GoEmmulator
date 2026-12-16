// UI logic for the Go compiler page. Needs cc.js (the compiler) loaded first.
const $ = id => document.getElementById(id), code = $('code'), out = $('out'), hlc = $('hlc');
const EX = {
"Hello World": "package main\n\nimport \"fmt\"\n\nfunc main() {\n\tfmt.Println(\"Hello, World!\")\n}\n",
"Read input (fmt.Scan)": "package main\n\nimport \"fmt\"\n\n// fmt.Scan reads from the console below; the program pauses until you type.\nfunc main() {\n\tvar name string\n\tvar a, b int\n\tfmt.Print(\"Your name: \")\n\tfmt.Scan(&name)\n\tfmt.Print(\"Two numbers: \")\n\tfmt.Scan(&a, &b)\n\tfmt.Printf(\"Hello, %s! %d + %d = %d\\n\", name, a, b, a+b)\n}\n",
"Structs, methods, interfaces": "package main\n\nimport \"fmt\"\n\ntype Shape interface {\n\tArea() float64\n\tName() string\n}\n\ntype Rect struct{ W, H float64 }\ntype Circle struct{ R float64 }\n\nfunc (r Rect) Area() float64   { return r.W * r.H }\nfunc (r Rect) Name() string    { return \"Rectangle\" }\nfunc (c Circle) Area() float64 { return 3.14159 * c.R * c.R }\nfunc (c Circle) Name() string  { return \"Circle\" }\n\ntype Stack struct{ items []int }\n\nfunc (s *Stack) Push(x int) { s.items = append(s.items, x) }\nfunc (s *Stack) Pop() int {\n\tx := s.items[len(s.items)-1]\n\ts.items = s.items[:len(s.items)-1]\n\treturn x\n}\n\nfunc main() {\n\tshapes := []Shape{Rect{2, 3}, Circle{1.5}}\n\ttotal := 0.0\n\tfor i, s := range shapes {\n\t\tfmt.Printf(\"%d: %s area=%.2f\\n\", i, s.Name(), s.Area())\n\t\ttotal += s.Area()\n\t}\n\tfmt.Printf(\"total=%.3f\\n\", total)\n\n\tst := &Stack{}\n\tst.Push(1)\n\tst.Push(2)\n\tst.Push(3)\n\tfmt.Println(st.Pop(), st.Pop(), len(st.items))\n}\n",
"Slices & maps": "package main\n\nimport (\n\t\"fmt\"\n\t\"strings\"\n)\n\nfunc main() {\n\twords := strings.Fields(\"the cat and the hat and the bat\")\n\tcounts := map[string]int{}\n\torder := []string{}\n\tfor _, w := range words {\n\t\tif counts[w] == 0 {\n\t\t\torder = append(order, w)\n\t\t}\n\t\tcounts[w]++\n\t}\n\tfor _, w := range order {\n\t\tfmt.Printf(\"%-4s %d\\n\", w, counts[w])\n\t}\n\n\tnums := make([]int, 0, 10)\n\tfor i := 1; i <= 10; i++ {\n\t\tnums = append(nums, i*i)\n\t}\n\tfmt.Println(nums, len(nums))\n\tfmt.Println(nums[2:5])\n\n\tgrid := make([][]int, 3)\n\tfor i := range grid {\n\t\tgrid[i] = make([]int, 3)\n\t\tfor j := range grid[i] {\n\t\t\tgrid[i][j] = i * j\n\t\t}\n\t}\n\tfmt.Println(grid)\n\tdelete(counts, \"the\")\n\tfmt.Println(counts[\"the\"], strings.ToUpper(\"done\"), strings.Join(order, \"-\"))\n}\n",
"Closures, multiple results, switch": "package main\n\nimport \"fmt\"\n\nconst (\n\tLow = iota\n\tMid\n\tHigh\n)\n\nfunc divmod(a, b int) (int, int) {\n\treturn a / b, a % b\n}\n\nfunc counter() func() int {\n\tn := 0\n\treturn func() int {\n\t\tn++\n\t\treturn n\n\t}\n}\n\nfunc level(n int) string {\n\tswitch {\n\tcase n < 10:\n\t\treturn \"low\"\n\tcase n < 100:\n\t\treturn \"mid\"\n\tdefault:\n\t\treturn \"high\"\n\t}\n}\n\nfunc main() {\n\tq, r := divmod(17, 5)\n\tfmt.Println(q, r, Low, Mid, High)\n\tnext := counter()\n\tfmt.Println(next(), next(), next())\n\tfmt.Println(level(5), level(50), level(500))\n\tswitch day := 3; day {\n\tcase 1, 7:\n\t\tfmt.Println(\"weekend\")\n\tcase 2, 3, 4, 5, 6:\n\t\tfmt.Println(\"weekday\")\n\t}\n\tvar total int64 = 1\n\tfor i := 2; i <= 15; i++ {\n\t\ttotal *= int64(i)\n\t}\n\tfmt.Println(\"15! =\", total)\n\tx, y := 1, 2\n\tx, y = y, x\n\tfmt.Println(x, y, 7/2, 7.0/2, 1<<10)\n}\n"
};

// ---------- syntax highlighting ----------
const CTL = new Set('break case continue default else for func go goto if import package range return select switch type var const defer fallthrough'.split(' '));
const TYPES = new Set('int int8 int16 int32 int64 uint uint8 uint16 uint32 uint64 float32 float64 bool string byte rune any error struct interface map chan'.split(' '));
const CONSTS = new Set('nil true false iota fmt strings math strconv os'.split(' '));
const TOKEN = /(\/\/[^\n]*|\/\*[\s\S]*?(?:\*\/|$))|("(?:\\.|[^"\\\n])*"?|`[^`]*`?|'(?:\\.|[^'\\\n])*'?)|((?!x)x)|((?!x)x)|(\b0[xX][0-9a-fA-F_]+\b|\b0[bBoO][0-7_]+\b|\b\d[\d_]*\.?[\d_]*(?:[eE][+-]?\d+)?\b|\.\d+\b)|([A-Za-z_]\w*)|([\s\S])/gm;
const esc = s => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
function highlight(src){
  let html = '';
  TOKEN.lastIndex = 0;
  let m, afterInclude = false;
  while((m = TOKEN.exec(src)) !== null){
    const t = m[0];
    if(m[1]) html += `<span class="k-com">${esc(t)}</span>`;
    else if(m[2]) html += `<span class="k-str">${esc(t)}</span>`;
    else if(m[3]){ html += `<span class="k-pre">${esc(t)}</span>`; afterInclude = /include/.test(t); continue; }
    else if(m[4]) html += afterInclude ? `<span class="k-str">${esc(t)}</span>` : esc(t);
    else if(m[5]) html += `<span class="k-num">${esc(t)}</span>`;
    else if(m[6]){
      let cls = '';
      if(CTL.has(t)) cls = 'k-ctl';
      else if(TYPES.has(t)) cls = 'k-type';
      else if(CONSTS.has(t) || (/^[A-Z][A-Z0-9_]{2,}$/.test(t))) cls = 'k-const';
      else if(/^\s*\(/.test(src.slice(TOKEN.lastIndex, TOKEN.lastIndex + 40))) cls = 'k-fn';
      html += cls ? `<span class="${cls}">${esc(t)}</span>` : esc(t);
    } else html += esc(t);
    if(!/^\s*$/.test(t)) afterInclude = false;
  }
  return html + '\n ';
}
const SAVE_KEY = 'go-code';   // sessionStorage: survives page reloads in this tab, cleared when the tab is closed
function paint(){ hlc.innerHTML = highlight(code.value); syncScroll(); try { sessionStorage.setItem(SAVE_KEY, code.value); } catch(e){} }
function syncScroll(){ hlc.style.transform = `translate(${-code.scrollLeft}px, ${-code.scrollTop}px)`; }
code.addEventListener('input', paint);
code.addEventListener('scroll', syncScroll);
code.addEventListener('keydown', e => {
  if(e.key === 'Tab'){ e.preventDefault(); code.setRangeText('    ', code.selectionStart, code.selectionEnd, 'end'); paint(); }
  else if(e.key === 'Enter' && (e.ctrlKey || e.metaKey)){ e.preventDefault(); run(); }
  else if(e.key === 'Enter' && !e.shiftKey && !e.altKey){
    const s = code.selectionStart, v = code.value, ls = v.lastIndexOf('\n', s - 1) + 1;
    let ind = /^[ \t]*/.exec(v.slice(ls, s))[0];
    if(/\{\s*$/.test(v.slice(ls, s))) ind += '    ';
    e.preventDefault(); code.setRangeText('\n' + ind, s, code.selectionEnd, 'end'); paint();
  }
});
for(const k in EX){ const o = document.createElement('option'); o.textContent = k; $('ex').appendChild(o); }
$('ex').onchange = () => { code.value = EX[$('ex').value]; code.scrollTop = 0; paint(); };
let saved = null; try { saved = sessionStorage.getItem(SAVE_KEY); } catch(e){}
code.value = saved !== null ? saved : EX["Hello World"]; paint();

// ---------- run / interactive console ----------
let sess = null, worker = null, runId = 0, workerBroken = false, pending = null, live = null;
const FALLBACK_TIMEOUT = 20000;   // only used when Web Workers are unavailable (e.g. opened from file://)
function span(cls, text){ const s = document.createElement('span'); if(cls) s.className = cls; s.textContent = text; return s; }

// --- live (streamed) output while a program is still running ---
function showLive(){
  if(!live || live.shown) return;
  live.shown = true; out.textContent = '';
  $('stop').style.display = ''; $('hint').textContent = 'Running... press Stop to cancel.';
  const buf = live.buf; live.buf = []; appendLive(buf);
}
function pushLive(chunks){ if(!live) return; if(live.shown) appendLive(chunks); else live.buf.push(...chunks); }
function appendLive(chunks){
  const near = out.scrollHeight - out.scrollTop - out.clientHeight < 40;
  for(const c of chunks){
    const dec = live.decs[c.s] || (live.decs[c.s] = new TextDecoder('utf-8'));
    const text = dec.decode(Uint8Array.from(c.t, ch => ch.charCodeAt(0)), {stream: true});
    if(!text) continue;
    if(!live.cur || live.cur.s !== c.s){
      const sp = document.createElement('span');
      if(c.s === 2) sp.className = 'e'; out.appendChild(sp); live.cur = {s: c.s, sp};
    }
    live.cur.sp.appendChild(document.createTextNode(text));   // many small nodes: appending to one huge node copies it every time
  }
  if(near) out.scrollTop = out.scrollHeight;
}
function endLive(){ if(live){ clearTimeout(live.timer); live = null; } $('stop').style.display = 'none'; }

function showPrompt(r){
    const inp = document.createElement('input');
    inp.setAttribute('aria-label', 'Program input'); inp.autocomplete = 'off'; inp.spellcheck = false;
    inp.oninput = () => { inp.style.width = Math.max(6, inp.value.length + 1) + 'ch'; };
    inp.onkeydown = e => {
      if(e.key === 'Enter'){ e.preventDefault(); submit(); }
      else if(e.ctrlKey && e.key.toLowerCase() === 'd'){ e.preventDefault(); sendEOF(); }
    };
    pending = {inp, outLen: r.outLen};
    out.appendChild(inp); inp.focus();
    $('send').style.display = ''; $('eof').style.display = '';
    $('hint').textContent = 'Waiting for input. Type it, then press Enter or Send.';
}

// --- final render (adds the echoed input lines) ---
function render(r){
  endLive();
  out.textContent = '';
  const names = {1: '', 2: 'e', 3: 'in'};
  for(const c of r.chunks) out.appendChild(span(names[c.stream], c.text));
  $('eof').style.display = 'none'; $('send').style.display = 'none'; $('hint').textContent = ''; pending = null;
  if(r.needInput) showPrompt(r);
  else {
    if(r.error) out.appendChild(span('e', '\n' + r.error + '\n'));
    out.appendChild(span('m', `\n[Program exited with code ${r.code} after ${r.ms} ms]`));
  }
  out.scrollTop = out.scrollHeight;
}

function finishStreamed(r){
  endLive(); $('hint').textContent = '';
  if(r.needInput){ showPrompt(r); return; }
  if(r.error) out.appendChild(span('e', '\n' + r.error + '\n'));
  out.appendChild(span('m', `\n[Program exited with code ${r.code} after ${r.ms} ms]`));
  out.scrollTop = out.scrollHeight;
}
// --- running: worker first, main thread as fallback ---
function makeWorker(){
  if(workerBroken) return null;
  try { return new Worker('worker.js'); } catch(e){ workerBroken = true; return null; }
}
(function probe(){
  const w = makeWorker(); if(!w) return;
  const t = setTimeout(() => { workerBroken = true; w.terminate(); }, 2500);
  w.onmessage = e => { if(e.data && e.data.t === 'pong'){ clearTimeout(t); w.terminate(); } };
  w.onerror = ev => { clearTimeout(t); workerBroken = true; if(ev.preventDefault) ev.preventDefault(); };
  w.postMessage({ping: 1});
})();
const runOpts = () => ({stdin: sess.input, eof: sess.eof, marks: sess.marks, startTime: sess.t0});
function stepMain(){
  endLive(); $('hint').textContent = 'Running...';
  const id = runId;
  setTimeout(() => {
    if(id !== runId || !sess) return;
    const o = runOpts(); o.timeoutMs = sess.ticks ? FALLBACK_TIMEOUT : 0;
    render(CC.run(sess.comp, o));
  }, 20);
}
function fallBackToMain(){
  endLive(); sess.useWorker = false;
  if(!sess.ticks){ sess.comp = CC.compile(sess.src, {ticks: true}); sess.ticks = true; }
  stepMain();
}
function step(){
  const id = ++runId;
  if(worker){ worker.terminate(); worker = null; }
  endLive();
  if(sess.deep || !sess.useWorker){ stepMain(); return; }
  const w = makeWorker();
  if(!w){ fallBackToMain(); return; }
  worker = w;
  live = {buf: [], shown: false, decs: {}, cur: null, timer: setTimeout(showLive, 150)};
  w.onmessage = e => {
    if(id !== runId) return;
    const m = e.data;
    if(m.t === 'out') pushLive(m.chunks);
    else if(m.t === 'done'){
      w.terminate(); worker = null;
      if(m.r.error && /stack overflow/i.test(m.r.error) && !sess.deep){
        sess.deep = true; stepMain(); return;   // the page's own thread has a deeper JS stack than a worker
      }
      if(m.r.streamed){ showLive(); finishStreamed(m.r); return; }
      render(m.r);
    }
  };
  w.onerror = ev => { if(id !== runId) return; if(ev.preventDefault) ev.preventDefault(); w.terminate(); worker = null; workerBroken = true; fallBackToMain(); };
  w.postMessage({comp: sess.comp, opts: runOpts()});
}

// --- input handling ---
function commit(){
  if(!pending) return false;
  const v = pending.inp.value;
  sess.marks.push({pos: pending.outLen, text: v + '\n'}); sess.input += v + '\n';
  return true;
}
function submit(){ if(commit()) step(); }
function sendEOF(){
  if(!pending) return;
  if(pending.inp.value !== '') commit();   // keep text typed but not yet sent
  sess.eof = true; step();
}
$('send').onclick = submit;
$('eof').onclick = sendEOF;
$('stop').onclick = () => {
  runId++; if(worker){ worker.terminate(); worker = null; }
  if(live && !live.shown) showLive();
  endLive(); sess = null; pending = null;
  out.appendChild(span('m', '\n[Stopped]')); $('hint').textContent = '';
};
out.addEventListener('click', () => { const i = out.querySelector('input'); if(i && !getSelection().toString()) i.focus(); });

function run(){
  endLive(); runId++; if(worker){ worker.terminate(); worker = null; }
  out.textContent = ''; $('hint').textContent = 'Compiling...'; $('send').style.display = $('eof').style.display = 'none';
  setTimeout(() => {
    const useWorker = !workerBroken;
    let comp;
    try { comp = CC.compile(code.value, {ticks: !useWorker}); }
    catch(e){
      $('hint').textContent = '';
      out.appendChild(span('e', e.line !== undefined ? `${main.go}:${e.line}: ${e.message}\n` : 'Compiler error: ' + e.message + '\n'));
      return;
    }
    sess = {comp, src: code.value, ticks: !useWorker, useWorker, input: '', eof: false, marks: [], t0: Date.now(), deep: false};
    step();
  }, 15);
}
$('run').onclick = run;

// ---------- download / open ----------
function download(name, text){
  const a = document.createElement('a');
  a.href = URL.createObjectURL(new Blob([text], {type: 'text/plain'})); a.download = name;
  document.body.appendChild(a); a.click();
  setTimeout(() => { URL.revokeObjectURL(a.href); a.remove(); }, 1000);
}
$('dl-c').onclick = () => download('main.go', code.value);
$('dl-out').onclick = () => download('output.txt', [...out.childNodes].filter(n => n.nodeName !== 'INPUT').map(n => n.textContent).join(''));
$('open').onchange = e => {
  const f = e.target.files[0]; if(!f) return;
  const rd = new FileReader(); rd.onload = () => { code.value = String(rd.result); code.scrollTop = 0; paint(); }; rd.readAsText(f); e.target.value = '';
};
