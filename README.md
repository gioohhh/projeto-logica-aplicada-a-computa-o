[README.md](https://github.com/user-attachments/files/35640331/README.md)
# Lógica Proposicional — Lista 2 (AB2, 2026.2)

Prof. Evandro Costa · Python 3.9+ · **um único arquivo (`logica.py`), sem dependências externas**.

- **Questão 1:** (i) equivalência por álgebra (tabela de equivalências) e por tabela-verdade · (ii) FNC · (iii) FND · (iv) SAT (DPLL) sobre a FNC.
- **Questão 2:** (i) tradução português → lógica proposicional · (ii) dedução natural (MP, MT, SH, SD, I&, E&) · (iii) consequência lógica com os 2 teoremas.
- **Front end:** interface web local que abre no navegador.

## Como executar
```bash
python logica.py                                  # abre a interface no navegador
python logica.py q1 equiv "P -> Q" "~Q -> ~P"     # Questão 1 em modo texto (equiv | fnc | fnd | sat)
python logica.py q1 fnc "P <-> Q"
python logica.py q1 sat "(P -> Q) & P & ~Q"
python logica.py q2 --exemplo 2                   # Questão 2 (exemplos 1 a 5)
python logica.py q2 --formal "P -> Q; Q -> R |- P -> R"
python logica.py testes                           # testes automáticos
```
Sintaxe: `~` não · `&` e · `v` ou · `->` implica · `<->` se e somente se · variáveis em MAIÚSCULAS · `1`/`0` constantes.

## Gerar executável (.exe)
No Windows, com Python instalado:
```bash
pip install pyinstaller
pyinstaller --onefile --name LogicaLista2 logica.py
```
O executável fica em `dist\LogicaLista2.exe` (duplo clique abre o navegador). Não versione a pasta `dist/`.

## Como cada item foi resolvido
- **Q1 (i)** Álgebra: leva A e B à mesma forma normal só com equivalências conhecidas, mostrando cada passo e a regra (bicondicional, implicação, dupla negação, De Morgan, distributiva, idempotência, identidade, dominação, complemento, absorção, comutatividade, associatividade). Tenta FNC, depois FND, depois verifica se FNC(A↔B) vira ⊤. Também faz a tabela-verdade completa, com contraexemplo.
- **Q1 (ii)/(iii)** Reescrita com prioridade: eliminar ↔/→, empurrar ~, simplificar, e só então distribuir (evita explosão de tamanho). Resultado conferido por tabela-verdade.
- **Q1 (iv)** A FNC de (ii) vira cláusulas e entra num DPLL (propagação unitária, literal puro, decisão com backtracking), com trace; o modelo é conferido na sentença original.
- **Q2 (i)** Tradutor por regras: se…então, A se B, somente se, sse, e/mas, ou / ou…ou (exclusivo), nem…nem, não / não é verdade que. Mesma frase ⇒ mesma letra; mostra legenda para conferência.
- **Q2 (ii)** Busca por fecho com as 6 regras; prova numerada com as linhas citadas.
- **Q2 (iii)** **T1:** `{P1..Pn} ⊨ Q` sse `(P1&…&Pn)→Q` é tautologia. **T2:** `{P1..Pn} ⊨ Q` sse `P1&…&Pn&~Q` é insatisfatível (conferido também com o SAT). *Confirme que são os dois teoremas vistos em sala.*

## Limitações
- Álgebra: se não iguala as formas normais, responde "inconclusivo" (a tabela-verdade decide).
- Dedução natural: as 6 regras são incompletas; falhar não prova invalidez. Se só faltar Dupla Negação, o programa avisa que usou DN como regra extra.
- Tradução: frases atômicas iguais devem ser escritas de forma idêntica; sujeito oculto ("João estuda e passa") e "e/ou" dentro de um átomo ("pão e manteiga") não são tratados.

## Registro de interações com LLM (pair programming)
> A lista exige documentar toda interação e a contribuição de cada parte. **Acrescente as suas interações.**

| # | Quem | Interação | Contribuição |
|---|---|---|---|
| 1 | Aluno | Enviou o enunciado da Lista 2 e pediu a resolução. | Definiu o problema. |
| 2 | LLM (Claude) | Escolheu Python e propôs a arquitetura (núcleo, Q1, Q2, testes). | Decisões de projeto e sintaxe. |
| 3 | LLM (Claude) | Escreveu o código das Questões 1 e 2. | Código-base. |
| 4 | LLM (Claude) | Testes aleatórios revelaram explosão de tamanho na FND com ↔ aninhados. | Correção: simplificar antes de distribuir. |
| 5 | LLM (Claude) | Criou testes automáticos (400 fórmulas vs. força bruta). | Verificação; todos passaram. |
| 6 | Aluno | Pediu front end executável; apontou erro de módulo ausente; pediu organização para o Git e depois tudo em um arquivo. | Requisitos e uso real. |
| 7 | LLM (Claude) | Criou o front end web local, reorganizou o repositório e unificou tudo em `logica.py`. | Front end e empacotamento. |
| 8 | **Aluno** | *(a preencher: revisão do código, dúvidas ao professor, novos testes, ajustes)* | *(a preencher)* |
