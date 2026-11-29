# Lógica Proposicional — Lista 2 (AB2, 2026.2)

Sistema em Python (sem dependências externas) para a Lista 2 de Lógica, com front end web local.

- **Questão 1:** equivalência (álgebra + tabela-verdade), FNC, FND e SAT (DPLL).
- **Questão 2:** tradução português → lógica, dedução natural (MP, MT, SH, SD, I&, E&) e consequência lógica (2 teoremas).

## Estrutura
```
app.py            front end (servidor local + página no navegador)
logica_core.py    parser, impressão, tabela-verdade
questao1.py       Questão 1
questao2.py       Questão 2
testes.py         testes automáticos
build_exe.bat     gera o .exe (Windows)
build_exe.sh      gera o executável (Linux/macOS)
docs/DOCUMENTACAO.md   detalhes, limitações e registro das interações com LLM
```

## Executar
Requer Python 3.9+. Mantenha todos os arquivos na mesma pasta.
```bash
python app.py                 # abre a interface no navegador
python questao1.py            # modo texto (menu)
python questao2.py --exemplo 2
python testes.py              # testes
```

## Gerar executável
Windows: duplo clique em `build_exe.bat` → `dist\LogicaLista2.exe`.

## Sintaxe das fórmulas
`~` não · `&` e · `v` ou · `->` implica · `<->` se e somente se · variáveis em MAIÚSCULAS.

Veja `docs/DOCUMENTACAO.md` para o registro das interações com LLM (pair programming).
