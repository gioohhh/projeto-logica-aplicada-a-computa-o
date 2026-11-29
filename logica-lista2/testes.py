# -*- coding: utf-8 -*-
"""Testes automáticos: compara os algoritmos com verificação por força bruta."""
import random
from logica_core import *
from questao1 import (fnc, fnd, equivalentes_tabela, equivalencia_algebrica,
                      resolver_sat, para_clausulas)
from questao2 import deduzir, traduzir_argumento, parse_formal, EXEMPLOS, conjuncao


def aleatoria(prof, nomes=("P", "Q", "R")):
    if prof == 0 or random.random() < 0.15:
        return Var(random.choice(nomes))
    op = random.choice(["not", "and", "or", "imp", "iff"])
    if op == "not":
        return Not(aleatoria(prof - 1))
    a, b = aleatoria(prof - 1), aleatoria(prof - 1)
    return {"and": And((a, b)), "or": Or((a, b)), "imp": Imp(a, b), "iff": Iff(a, b)}[op]


def eh_fnc(f):
    cl = f.args if isinstance(f, And) else (f,)
    return all(isinstance(c, (Var, Not, Const)) or
               (isinstance(c, Or) and all(isinstance(l, (Var, Not)) for l in c.args)) for c in cl)


def eh_fnd(f):
    ts = f.args if isinstance(f, Or) else (f,)
    return all(isinstance(t, (Var, Not, Const)) or
               (isinstance(t, And) and all(isinstance(l, (Var, Not)) for l in t.args)) for t in ts)


random.seed(2026)
for _ in range(400):
    f = aleatoria(4)
    c, _p = fnc(f)
    d, _p = fnd(f)
    assert equivalentes_tabela(f, c) and eh_fnc(c), fmt(f)
    assert equivalentes_tabela(f, d) and eh_fnd(d), fmt(f)
    sat, modelo = resolver_sat(f, verbose=False)
    forca_bruta = any(avaliar(f, v) for v in valoracoes(variaveis(f)))
    assert sat == forca_bruta, fmt(f)
    if sat:
        assert avaliar(f, modelo), fmt(f)
print("OK: 400 fórmulas aleatórias — FNC, FND e SAT conferem com a tabela-verdade")

# a prova algébrica nunca pode afirmar equivalência falsa
for _ in range(300):
    a, b = aleatoria(3), aleatoria(3)
    if equivalencia_algebrica(a, b, verbose=False):
        assert equivalentes_tabela(a, b), (fmt(a), fmt(b))
print("OK: método algébrico nunca erra (quando prova A≡B, a tabela confirma)")

# equivalências clássicas que a álgebra deve provar
classicas = [("P -> Q", "~Q -> ~P"), ("P -> Q", "~P v Q"), ("~(P & Q)", "~P v ~Q"),
             ("P <-> Q", "(P & Q) v (~P & ~Q)"), ("P v (Q & R)", "(P v Q) & (P v R)"),
             ("P -> (Q -> R)", "(P & Q) -> R"), ("P & (P v Q)", "P"), ("~~P", "P"),
             ("P <-> Q", "(P -> Q) & (Q -> P)"), ("~(P -> Q)", "P & ~Q")]
for x, y in classicas:
    assert equivalencia_algebrica(parse(x), parse(y), verbose=False), (x, y)
print(f"OK: {len(classicas)} equivalências clássicas provadas algebricamente")

# dedução natural
casos = [("P -> Q; P |- Q", True), ("P -> Q; ~Q |- ~P", True),
         ("P -> Q; Q -> R |- P -> R", True), ("P v Q; ~P |- Q", True),
         ("P; Q |- P & Q", True), ("P & Q |- Q", True),
         ("P -> Q; Q |- P", False), ("P -> Q; ~P |- ~Q", False),
         ("(P & Q) -> R; P; Q |- R", True), ("P -> Q; P -> R; P |- Q & R", True)]
for txt, esperado in casos:
    prem, concl = parse_formal(txt)
    assert (deduzir(prem, concl) is not None) == esperado, txt
    if esperado:   # prova encontrada ⇒ argumento realmente válido
        imp = Imp(conjuncao(prem), concl)
        assert all(avaliar(imp, v) for v in valoracoes(variaveis(imp)))
print(f"OK: {len(casos)} casos de dedução natural")

# toda prova encontrada em argumentos aleatórios deve ser semanticamente válida
for _ in range(300):
    prem = [aleatoria(2) for _ in range(random.randint(1, 3))]
    concl = aleatoria(2)
    if deduzir(prem, concl) is not None:
        imp = Imp(conjuncao(prem), concl)
        assert all(avaliar(imp, v) for v in valoracoes(variaveis(imp))), (prem, concl)
print("OK: provas da dedução natural são sempre corretas (correção verificada)")

# tradução dos exemplos
esperados = {1: ("P → Q", "P", "Q"), 2: ("P → Q", "~Q", "~P"), 4: ("P v Q", "~P", "Q")}
for n, (p1, p2, c) in esperados.items():
    fp, fc, _ = traduzir_argumento(EXEMPLOS[n])
    assert [fmt(x) for x in fp] == [p1, p2] and fmt(fc) == c, n
fp, fc, _ = traduzir_argumento("Se chove e faz frio, então fico em casa.\nNão fico em casa.\nLogo, não chove ou não faz frio.")
assert fmt(fp[0]) == "P & Q → R" and fmt(fc) == "~P v ~Q"
print("OK: tradução de português para lógica")
print("\nTODOS OS TESTES PASSARAM")
