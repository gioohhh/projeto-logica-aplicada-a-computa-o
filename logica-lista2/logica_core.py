# -*- coding: utf-8 -*-
"""
logica_core.py — Núcleo comum às Questões 1 e 2 (Lista 2 de Lógica, AB2, 2026.2)

Contém: representação de fórmulas (AST), analisador sintático (parser),
impressão, avaliação e tabela-verdade da lógica proposicional.

Sintaxe aceita (variáveis em MAIÚSCULAS: P, Q, R, P1...):
    negação        ~   ¬   !
    conjunção      &   ∧   ^
    disjunção      v   ∨   |        ('v' minúsculo)
    condicional    ->  →   =>
    bicondicional  <-> ↔   <=>
    constantes     1 / ⊤ (verdadeiro)   0 / ⊥ (falso)
Precedência (da maior para a menor): ~  >  &  >  v  >  ->  >  <->
O condicional é associativo à direita.
"""
from __future__ import annotations
import re
from dataclasses import dataclass
from itertools import product


class ErroSintaxe(Exception):
    pass


# ----------------------------------------------------------------- AST ----
@dataclass(frozen=True)
class Var:
    nome: str

@dataclass(frozen=True)
class Const:
    valor: bool

@dataclass(frozen=True)
class Not:
    arg: object

@dataclass(frozen=True)
class And:
    args: tuple

@dataclass(frozen=True)
class Or:
    args: tuple

@dataclass(frozen=True)
class Imp:
    ant: object
    cons: object

@dataclass(frozen=True)
class Iff:
    esq: object
    dir: object


# -------------------------------------------------------------- Parser ----
_TOKENS = re.compile(
    r"\s*(?:(?P<IFF><->|<=>|↔)|(?P<IMP>->|=>|→)|(?P<NOT>~|¬|!)|(?P<AND>&|∧|\^)"
    r"|(?P<OR>\||∨|v)|(?P<PAR>[()])|(?P<VAR>[A-Z][A-Z0-9_]*)|(?P<CONST>⊤|⊥|1|0))"
)


def _tokenizar(texto: str):
    texto = texto.strip()
    pos, toks = 0, []
    while pos < len(texto):
        m = _TOKENS.match(texto, pos)
        if not m:
            raise ErroSintaxe(f"Símbolo inesperado perto de '{texto[pos:pos+8]}'")
        pos = m.end()
        toks.append((m.lastgroup, m.group(m.lastgroup)))
    return toks


def parse(texto: str):
    """Converte texto em fórmula. And/Or saem binários (associativos à esquerda)."""
    toks = _tokenizar(texto)
    if not toks:
        raise ErroSintaxe("Fórmula vazia")
    i = [0]

    def tipo():
        return toks[i[0]][0] if i[0] < len(toks) else None

    def comer():
        t = toks[i[0]]
        i[0] += 1
        return t

    def p_iff():
        f = p_imp()
        while tipo() == "IFF":
            comer()
            f = Iff(f, p_imp())
        return f

    def p_imp():
        f = p_or()
        if tipo() == "IMP":
            comer()
            return Imp(f, p_imp())
        return f

    def p_or():
        f = p_and()
        while tipo() == "OR":
            comer()
            f = Or((f, p_and()))
        return f

    def p_and():
        f = p_not()
        while tipo() == "AND":
            comer()
            f = And((f, p_not()))
        return f

    def p_not():
        t = tipo()
        if t == "NOT":
            comer()
            return Not(p_not())
        if t == "PAR":
            if toks[i[0]][1] == "(":
                comer()
                f = p_iff()
                if tipo() != "PAR" or comer()[1] != ")":
                    raise ErroSintaxe("Faltou fechar parêntese ')'")
                return f
            raise ErroSintaxe("Parêntese ')' inesperado")
        if t == "VAR":
            return Var(comer()[1])
        if t == "CONST":
            return Const(comer()[1] in ("1", "⊤"))
        raise ErroSintaxe("Fórmula incompleta (esperava variável, '~' ou '(')")

    f = p_iff()
    if i[0] != len(toks):
        raise ErroSintaxe(f"Sobrou texto após a fórmula: '{toks[i[0]][1]}'")
    return f


# ------------------------------------------------------------ Impressão ----
def _prec(f):
    return {Iff: 1, Imp: 2, Or: 3, And: 4, Not: 5}.get(type(f), 6)


def fmt(f, ctx=0) -> str:
    """Texto da fórmula com o mínimo de parênteses (And dentro de Or fica entre parênteses)."""
    if isinstance(f, Var):
        return f.nome
    if isinstance(f, Const):
        return "⊤" if f.valor else "⊥"
    if isinstance(f, Not):
        s = "~" + fmt(f.arg, 5)
    elif isinstance(f, And):
        s = " & ".join(fmt(a, 4) for a in f.args)
    elif isinstance(f, Or):
        s = " v ".join(fmt(a, 4.5) for a in f.args)
    elif isinstance(f, Imp):
        s = f"{fmt(f.ant, 3)} → {fmt(f.cons, 2)}"
    elif isinstance(f, Iff):
        s = f"{fmt(f.esq, 2)} ↔ {fmt(f.dir, 2)}"
    else:
        raise TypeError(f)
    return f"({s})" if _prec(f) < ctx else s


# ------------------------------------------------- Avaliação / variáveis ----
def variaveis(*formulas):
    nomes = set()

    def vis(f):
        if isinstance(f, Var):
            nomes.add(f.nome)
        elif isinstance(f, Not):
            vis(f.arg)
        elif isinstance(f, (And, Or)):
            for a in f.args:
                vis(a)
        elif isinstance(f, Imp):
            vis(f.ant); vis(f.cons)
        elif isinstance(f, Iff):
            vis(f.esq); vis(f.dir)

    for f in formulas:
        vis(f)
    return sorted(nomes)


def avaliar(f, v: dict) -> bool:
    if isinstance(f, Var):
        return v[f.nome]
    if isinstance(f, Const):
        return f.valor
    if isinstance(f, Not):
        return not avaliar(f.arg, v)
    if isinstance(f, And):
        return all(avaliar(a, v) for a in f.args)
    if isinstance(f, Or):
        return any(avaliar(a, v) for a in f.args)
    if isinstance(f, Imp):
        return (not avaliar(f.ant, v)) or avaliar(f.cons, v)
    if isinstance(f, Iff):
        return avaliar(f.esq, v) == avaliar(f.dir, v)
    raise TypeError(f)


def valoracoes(nomes):
    """Todas as valorações, de VV...V até FF...F (ordem usual das tabelas-verdade)."""
    for vals in product([True, False], repeat=len(nomes)):
        yield dict(zip(nomes, vals))


def tabela_verdade(colunas, nomes=None):
    nomes = nomes if nomes is not None else variaveis(*colunas)
    return nomes, [(v, [avaliar(c, v) for c in colunas]) for v in valoracoes(nomes)]


def texto_tabela(colunas, nomes=None, rotulos=None) -> str:
    """Tabela-verdade formatada (V/F). 'rotulos' substitui o texto das colunas."""
    nomes, linhas = tabela_verdade(colunas, nomes)
    cab = list(nomes) + (rotulos or [fmt(c) for c in colunas])
    larg = [max(len(h), 1) for h in cab]
    sep = "─┼─".join("─" * w for w in larg)
    out = [" │ ".join(h.center(w) for h, w in zip(cab, larg)), sep]
    for v, res in linhas:
        cels = ["V" if v[n] else "F" for n in nomes] + ["V" if r else "F" for r in res]
        out.append(" │ ".join(c.center(w) for c, w in zip(cels, larg)))
    return "\n".join(out)


def ler_formula(texto: str):
    return parse(texto)
