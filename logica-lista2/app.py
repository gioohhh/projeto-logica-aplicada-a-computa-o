# -*- coding: utf-8 -*-
"""
app.py — Front end (interface web local) da Lista 2 de Lógica.
Sobe um servidor SÓ na sua máquina (127.0.0.1) e abre o navegador.
Não precisa de internet nem de bibliotecas externas.

    python app.py                 # abre http://127.0.0.1:<porta>
Para gerar o executável (.exe): execute build_exe.bat (Windows) ou build_exe.sh.
"""
import contextlib
import io
import json
import socket
import threading
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

from logica_core import ErroSintaxe, parse
import questao1 as q1
import questao2 as q2

_trava = threading.Lock()


def executar(d: dict) -> str:
    """Roda a ação pedida pela página e devolve tudo que o programa imprimiria."""
    buf = io.StringIO()
    acao = d.get("acao")
    with _trava, contextlib.redirect_stdout(buf):
        try:
            if acao == "equiv":
                q1.comando_equiv(d["a"], d["b"])
            elif acao in ("fnc", "fnd"):
                q1.comando_forma(d["a"], acao)
            elif acao == "sat":
                q1.comando_sat(d["a"])
            elif acao in ("traduzir", "analisar"):
                formal = (d.get("formal") or "").strip()
                if formal:
                    fp, fc = q2.parse_formal(formal)
                else:
                    if not (d.get("texto") or "").strip():
                        raise ValueError("Digite o argumento em português (ou a versão formal).")
                    fp, fc = q2.tela_traducao(d["texto"])
                if acao == "analisar":
                    q2.processar(fp, fc)
            else:
                print("Ação desconhecida.")
        except ErroSintaxe as e:
            print(f"Erro de sintaxe: {e}")
        except (ValueError, KeyError) as e:
            print(f"Erro: {e}")
        except RuntimeError as e:
            print(f"Erro: {e}")
    return buf.getvalue()


PAGINA = r"""<!doctype html>
<html lang="pt-BR"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Lógica — Lista 2 (AB2)</title>
<style>
:root{--bg:#f6f7f9;--card:#fff;--fg:#1c2330;--mut:#5c6678;--bd:#d9dee7;--ac:#2f5fd0;--acfg:#fff;--out:#101624;--outfg:#e6ecf5}
@media (prefers-color-scheme:dark){:root{--bg:#12151c;--card:#1a1f2b;--fg:#e8ecf4;--mut:#9aa5b8;--bd:#2c3446;--ac:#6d93ff;--acfg:#0d1220;--out:#0a0d14;--outfg:#dbe4f3}}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--fg);font:15px/1.45 system-ui,Segoe UI,sans-serif}
header{padding:18px 24px 6px}h1{margin:0;font-size:20px}header p{margin:4px 0 0;color:var(--mut);font-size:13px}
main{max-width:1000px;margin:0 auto;padding:12px 24px 40px}
.tabs{display:flex;gap:6px;margin:8px 0 0}.tabs button{padding:9px 16px;border:1px solid var(--bd);border-bottom:none;border-radius:8px 8px 0 0;background:transparent;color:var(--mut);cursor:pointer;font:inherit}
.tabs button.on{background:var(--card);color:var(--fg);font-weight:600}
.card{background:var(--card);border:1px solid var(--bd);border-radius:0 8px 8px 8px;padding:18px}
label{display:block;font-size:13px;color:var(--mut);margin:10px 0 4px}
input[type=text],textarea,select{width:100%;padding:9px 10px;border:1px solid var(--bd);border-radius:6px;background:var(--bg);color:var(--fg);font:15px ui-monospace,Consolas,monospace}
textarea{min-height:130px;resize:vertical;font-family:inherit}
.row{display:flex;gap:8px;flex-wrap:wrap;margin-top:12px;align-items:center}
button.b{padding:9px 14px;border:1px solid var(--ac);background:var(--ac);color:var(--acfg);border-radius:6px;cursor:pointer;font:inherit;font-weight:600}
button.b.alt{background:transparent;color:var(--ac)}
button.sym{padding:5px 11px;border:1px solid var(--bd);background:var(--bg);color:var(--fg);border-radius:6px;cursor:pointer;font:16px ui-monospace,monospace}
.hint{font-size:12.5px;color:var(--mut);margin-top:8px}
pre{background:var(--out);color:var(--outfg);padding:14px;border-radius:8px;overflow:auto;max-height:560px;font:13.5px/1.45 ui-monospace,Consolas,monospace;margin:16px 0 0;white-space:pre}
.hid{display:none}
</style></head><body>
<header><h1>Lógica Proposicional — Lista 2 (AB2, 2026.2)</h1>
<p>Questão 1: equivalência, FNC, FND e SAT · Questão 2: tradução, dedução natural e consequência lógica</p></header>
<main>
<div class="tabs"><button id="t1" class="on">Questão 1</button><button id="t2">Questão 2</button></div>
<div class="card">
 <section id="s1">
  <label>Sentença A</label><input type="text" id="a" value="P -> Q" spellcheck="false">
  <label>Sentença B (só para equivalência)</label><input type="text" id="b" value="~Q -> ~P" spellcheck="false">
  <div class="row" id="syms"></div>
  <div class="hint">Use ~ (não), &amp; (e), v (ou), -&gt; (implica), &lt;-&gt; (se e somente se). Variáveis em maiúsculas.</div>
  <div class="row">
   <button class="b" data-a="equiv">(i) Equivalência A ≡ B</button>
   <button class="b alt" data-a="fnc">(ii) FNC de A</button>
   <button class="b alt" data-a="fnd">(iii) FND de A</button>
   <button class="b alt" data-a="sat">(iv) SAT de A</button>
  </div>
 </section>
 <section id="s2" class="hid">
  <label>Exemplos</label><select id="ex"><option value="">— escolha um exemplo —</option></select>
  <label>Argumento em português (uma sentença por linha; a conclusão começa com “Logo,” ou “Portanto,”)</label>
  <textarea id="texto" spellcheck="false"></textarea>
  <label>Ou digite já na forma formal (opcional; tem prioridade): <code>P -&gt; Q; P |- Q</code></label>
  <input type="text" id="formal" spellcheck="false">
  <div class="row">
   <button class="b alt" data-a="traduzir">(i) Só traduzir</button>
   <button class="b" data-a="analisar">(i)+(ii)+(iii) Traduzir e analisar</button>
  </div>
 </section>
 <pre id="out">A saída aparece aqui.</pre>
</div></main>
<script>
const EX = __EXEMPLOS__;
const $ = id => document.getElementById(id);
let foco = $('a');
['a','b','formal'].forEach(i => $(i).addEventListener('focus', e => foco = e.target));
['~','&','v','->','<->','(',')'].forEach(s => { const b=document.createElement('button'); b.className='sym'; b.textContent=s;
  b.onclick=()=>{ const el=foco, p=el.selectionStart??el.value.length; el.value=el.value.slice(0,p)+s+el.value.slice(el.selectionEnd??p); el.focus(); el.selectionStart=el.selectionEnd=p+s.length; }; $('syms').appendChild(b); });
Object.keys(EX).forEach(k => { const o=document.createElement('option'); o.value=k; o.textContent='Exemplo '+k+': '+EX[k].split('\n')[0]; $('ex').appendChild(o); });
$('ex').onchange = () => { $('texto').value = EX[$('ex').value] || ''; $('formal').value=''; };
function aba(n){ $('s1').classList.toggle('hid',n!==1); $('s2').classList.toggle('hid',n!==2); $('t1').classList.toggle('on',n===1); $('t2').classList.toggle('on',n===2); $('out').textContent='A saída aparece aqui.'; }
$('t1').onclick=()=>aba(1); $('t2').onclick=()=>aba(2);
document.querySelectorAll('button[data-a]').forEach(b => b.onclick = async () => {
  $('out').textContent = 'Calculando...';
  try {
    const r = await fetch('/api', {method:'POST', headers:{'Content-Type':'application/json'},
      body: JSON.stringify({acao:b.dataset.a, a:$('a').value, b:$('b').value, texto:$('texto').value, formal:$('formal').value})});
    $('out').textContent = (await r.json()).saida;
  } catch(e) { $('out').textContent = 'Falha ao falar com o programa: ' + e; }
});
</script></body></html>
"""


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def _enviar(self, corpo: bytes, tipo: str):
        self.send_response(200)
        self.send_header("Content-Type", tipo)
        self.send_header("Content-Length", str(len(corpo)))
        self.end_headers()
        self.wfile.write(corpo)

    def do_GET(self):
        html = PAGINA.replace("__EXEMPLOS__", json.dumps(q2.EXEMPLOS, ensure_ascii=False))
        self._enviar(html.encode("utf-8"), "text/html; charset=utf-8")

    def do_POST(self):
        n = int(self.headers.get("Content-Length", 0))
        try:
            dados = json.loads(self.rfile.read(n).decode("utf-8"))
            saida = executar(dados)
        except Exception as e:                      # nunca derrubar o servidor
            saida = f"Erro inesperado: {e}"
        self._enviar(json.dumps({"saida": saida}, ensure_ascii=False).encode("utf-8"),
                     "application/json; charset=utf-8")


def porta_livre():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def main():
    porta = porta_livre()
    srv = ThreadingHTTPServer(("127.0.0.1", porta), Handler)
    url = f"http://127.0.0.1:{porta}"
    print(f"Lógica — Lista 2 rodando em {url}\n(feche esta janela ou pressione Ctrl+C para encerrar)", flush=True)
    threading.Timer(0.6, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
