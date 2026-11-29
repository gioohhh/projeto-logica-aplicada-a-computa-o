# -*- coding: utf-8 -*-
"""
logica.py — Lista 2 de Lógica (AB2, 2026.2), tudo em um único arquivo.

Questão 1: equivalência (álgebra + tabela-verdade), FNC, FND e SAT (DPLL).
Questão 2: tradução português→lógica, dedução natural (MP, MT, SH, SD, I&, E&)
           e consequência lógica (2 teoremas).

Uso:
    python logica.py                 # abre a interface no navegador (padrão)
    python logica.py q1 ...          # Questão 1 em modo texto  (ex.: q1 equiv "P -> Q" "~Q -> ~P")
    python logica.py q2 ...          # Questão 2 em modo texto  (ex.: q2 --exemplo 2)
    python logica.py testes          # testes automáticos
Sintaxe: ~ não · & e · v ou · -> implica · <-> se e somente se · variáveis MAIÚSCULAS
Requer apenas Python 3.9+ (sem bibliotecas externas).
"""
from __future__ import annotations
import argparse
import contextlib
import io
import json
import random
import re
import socket
import sys
import threading
import webbrowser
from dataclasses import dataclass
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from itertools import product


# ======================================================================
#  NÚCLEO: parser, impressão, tabela-verdade
# ======================================================================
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


# ======================================================================
#  QUESTÃO 1
# ======================================================================
# ======================================================================
#  Construtores que aplicam a ASSOCIATIVIDADE (achatam And/Or aninhados)
# ======================================================================
def mk_and(args):
    plano = []
    for a in args:
        plano.extend(a.args if isinstance(a, And) else [a])
    if not plano:
        return Const(True)
    return plano[0] if len(plano) == 1 else And(tuple(plano))


def mk_or(args):
    plano = []
    for a in args:
        plano.extend(a.args if isinstance(a, Or) else [a])
    if not plano:
        return Const(False)
    return plano[0] if len(plano) == 1 else Or(tuple(plano))


def achatar(f):
    if isinstance(f, Not):
        return Not(achatar(f.arg))
    if isinstance(f, And):
        return mk_and([achatar(a) for a in f.args])
    if isinstance(f, Or):
        return mk_or([achatar(a) for a in f.args])
    if isinstance(f, Imp):
        return Imp(achatar(f.ant), achatar(f.cons))
    if isinstance(f, Iff):
        return Iff(achatar(f.esq), achatar(f.dir))
    return f


def eh_literal(f):
    return isinstance(f, Var) or (isinstance(f, Not) and isinstance(f.arg, Var))


def neg_lit(l):
    return l.arg if isinstance(l, Not) else Not(l)


# ======================================================================
#  Regras da tabela de equivalências (cada regra devolve (novo, nome) ou None)
# ======================================================================
def r_bicond(f):
    if isinstance(f, Iff):
        return (mk_and([Imp(f.esq, f.dir), Imp(f.dir, f.esq)]),
                "Bicondicional: P↔Q ≡ (P→Q) & (Q→P)")


def r_impl(f):
    if isinstance(f, Imp):
        return mk_or([Not(f.ant), f.cons]), "Implicação: P→Q ≡ ~P v Q"


def r_not_const(f):
    if isinstance(f, Not) and isinstance(f.arg, Const):
        return Const(not f.arg.valor), "Negação de constante: ~⊤ ≡ ⊥ , ~⊥ ≡ ⊤"


def r_dupla_neg(f):
    if isinstance(f, Not) and isinstance(f.arg, Not):
        return f.arg.arg, "Dupla negação: ~~P ≡ P"


def r_de_morgan(f):
    if isinstance(f, Not) and isinstance(f.arg, And):
        return (mk_or([Not(a) for a in f.arg.args]),
                "De Morgan: ~(P & Q) ≡ ~P v ~Q")
    if isinstance(f, Not) and isinstance(f.arg, Or):
        return (mk_and([Not(a) for a in f.arg.args]),
                "De Morgan: ~(P v Q) ≡ ~P & ~Q")


def r_distrib_fnc(f):
    if isinstance(f, Or):
        for i, a in enumerate(f.args):
            if isinstance(a, And):
                novos = [mk_or(f.args[:i] + (c,) + f.args[i + 1:]) for c in a.args]
                return (mk_and(novos),
                        "Distributiva: P v (Q & R) ≡ (P v Q) & (P v R)")


def r_distrib_fnd(f):
    if isinstance(f, And):
        for i, a in enumerate(f.args):
            if isinstance(a, Or):
                novos = [mk_and(f.args[:i] + (c,) + f.args[i + 1:]) for c in a.args]
                return (mk_or(novos),
                        "Distributiva: P & (Q v R) ≡ (P & Q) v (P & R)")


def r_simplifica(f):
    """Dominação, Identidade, Complemento, Idempotência e Absorção (n-ária)."""
    if not isinstance(f, (And, Or)):
        return None
    e_and = isinstance(f, And)
    mk, Dual = (mk_and, Or) if e_and else (mk_or, And)
    mk_dual = mk_or if e_and else mk_and
    op, opd = ("&", "v") if e_and else ("v", "&")
    neutro, dominante = Const(e_and), Const(not e_and)
    args = f.args

    if dominante in args:
        return dominante, (f"Dominação: P & ⊥ ≡ ⊥" if e_and else "Dominação: P v ⊤ ≡ ⊤")
    if neutro in args:
        return (mk([a for a in args if a != neutro]),
                ("Identidade: P & ⊤ ≡ P" if e_and else "Identidade: P v ⊥ ≡ P"))
    if any(Not(a) in args for a in args):
        return dominante, (f"Complemento: P & ~P ≡ ⊥" if e_and else "Complemento: P v ~P ≡ ⊤")
    unicos = tuple(dict.fromkeys(args))
    if len(unicos) != len(args):
        return mk(unicos), f"Idempotência: P {op} P ≡ P"
    # Absorção: P & (P v Q) ≡ P   (generalizada: se os componentes de X ⊂ componentes de Y, Y some)
    comps = [set(a.args) if isinstance(a, Dual) else {a} for a in args]
    for i in range(len(args)):
        for j in range(len(args)):
            if i != j and comps[j] < comps[i]:
                return (mk([a for k, a in enumerate(args) if k != i]),
                        f"Absorção: P {op} (P {opd} Q) ≡ P")
    # P & (~P v Q) ≡ P & Q   (= Distributiva + Complemento + Identidade)
    for x in args:
        if eh_literal(x):
            nx = neg_lit(x)
            for i, y in enumerate(args):
                if isinstance(y, Dual) and nx in y.args:
                    novo_y = mk_dual([a for a in y.args if a != nx])
                    return (mk(args[:i] + (novo_y,) + args[i + 1:]),
                            f"Absorção c/ complemento: P {op} (~P {opd} Q) ≡ P {op} Q "
                            f"(Distributiva + Complemento + Identidade)")
    return None


def aplicar(f, regras):
    """Aplica a primeira regra possível (de cima para baixo, da esquerda p/ direita)."""
    for r in regras:
        res = r(f)
        if res is not None:
            return res
    if isinstance(f, Not):
        s = aplicar(f.arg, regras)
        return (Not(s[0]), s[1]) if s else None
    if isinstance(f, (And, Or)):
        mk = mk_and if isinstance(f, And) else mk_or
        for i, a in enumerate(f.args):
            s = aplicar(a, regras)
            if s:
                return mk(f.args[:i] + (s[0],) + f.args[i + 1:]), s[1]
        return None
    if isinstance(f, Imp):
        s = aplicar(f.ant, regras)
        if s:
            return Imp(s[0], f.cons), s[1]
        s = aplicar(f.cons, regras)
        return (Imp(f.ant, s[0]), s[1]) if s else None
    if isinstance(f, Iff):
        s = aplicar(f.esq, regras)
        if s:
            return Iff(s[0], f.dir), s[1]
        s = aplicar(f.dir, regras)
        return (Iff(f.esq, s[0]), s[1]) if s else None
    return None


# ----------------------------------------------------------- ordenação ----
def _chave(f):
    return (len(fmt(f)), fmt(f))


def ordenar(f):
    """Comutatividade: ordem canônica dos operandos (para comparar fórmulas)."""
    if isinstance(f, Not):
        return Not(ordenar(f.arg))
    if isinstance(f, (And, Or)):
        args = sorted((ordenar(a) for a in f.args), key=_chave)
        return And(tuple(args)) if isinstance(f, And) else Or(tuple(args))
    if isinstance(f, Imp):
        return Imp(ordenar(f.ant), ordenar(f.cons))
    if isinstance(f, Iff):
        return Iff(ordenar(f.esq), ordenar(f.dir))
    return f


# ----------------------------------------------------------- normalização ----
def normalizar(f, forma: str, limite: int = 5000):
    """Leva f à 'fnc' ou 'fnd'. Devolve (forma_final, passos[(regra, fórmula)])."""
    distrib = r_distrib_fnc if forma == "fnc" else r_distrib_fnd
    fases = [[r_bicond, r_impl],
             [r_not_const, r_dupla_neg, r_de_morgan],
             [r_simplifica],
             [distrib]]
    f = achatar(f)
    passos = [("Fórmula inicial (Associatividade aplicada)", f)]
    # Prioridade global: eliminar →/↔, empurrar ~, SIMPLIFICAR, e só então distribuir
    # (simplificar antes de distribuir evita a explosão do tamanho da fórmula).
    while True:
        for fase in fases:
            res = aplicar(f, fase)
            if res is not None:
                f, nome = res
                passos.append((nome, f))
                break
        else:
            break
        if len(passos) > limite:
            raise RuntimeError("Fórmula grande demais para o método algébrico")
    ordenada = ordenar(f)
    if ordenada != f:
        passos.append(("Comutatividade (ordem canônica dos operandos)", ordenada))
    return ordenada, passos


def fnc(f):
    return normalizar(f, "fnc")


def fnd(f):
    return normalizar(f, "fnd")


def mostrar_passos(passos, prefixo="   "):
    for k, (regra, f) in enumerate(passos):
        if k == 0:
            print(f"{prefixo}    {fmt(f)}        [{regra}]")
        else:
            print(f"{prefixo}≡   {fmt(f)}        [{regra}]")


# ======================================================================
#  (i) Equivalência: algébrica + tabela-verdade
# ======================================================================
def equivalentes_tabela(a, b):
    nomes = variaveis(a, b)
    return all(avaliar(a, v) == avaliar(b, v) for v in valoracoes(nomes))


def equivalencia_algebrica(a, b, verbose=True):
    """
    Estratégia algébrica: leva A e B à mesma forma normal usando só equivalências
    conhecidas. 1) FNC de ambas; 2) FND de ambas; 3) FNC de (A↔B) reduz a ⊤?
    Se alguma tentativa dá formas iguais (ou ⊤), A ≡ B está PROVADO algebricamente.
    Se nenhuma dá, o método é inconclusivo (não prova a não-equivalência).
    """
    tentativas = []
    for nome, g in (("FNC", fnc), ("FND", fnd)):
        fa, pa = g(a)
        fb, pb = g(b)
        tentativas.append((nome, fa, pa, fb, pb))
        if verbose:
            print(f"\n  ── Álgebra: levando A à {nome} ──")
            mostrar_passos(pa)
            print(f"\n  ── Álgebra: levando B à {nome} ──")
            mostrar_passos(pb)
            print(f"\n  {nome}(A) = {fmt(fa)}\n  {nome}(B) = {fmt(fb)}")
        if fa == fb:
            if verbose:
                print(f"  As duas {nome} são idênticas (a menos de comutatividade).")
            return True
        if verbose:
            print(f"  As {nome} diferem → tentando outro caminho...")
    fbic, pbic = fnc(Iff(a, b))
    if verbose:
        print("\n  ── Álgebra: FNC de (A ↔ B) ──")
        mostrar_passos(pbic)
    if fbic == Const(True):
        if verbose:
            print("  A↔B reduziu-se a ⊤ (tautologia), logo A ≡ B.")
        return True
    if verbose:
        print("  A↔B não se reduziu a ⊤ pelas regras usadas: método algébrico INCONCLUSIVO.")
    return False


def comando_equiv(txt_a, txt_b):
    a, b = parse(txt_a), parse(txt_b)
    print(f"\nA = {fmt(a)}\nB = {fmt(b)}")
    print("\n══ Método 1: ÁLGEBRA (tabela de equivalências) ══")
    alg = equivalencia_algebrica(a, b)
    print("\n══ Método 2: TABELA-VERDADE ══")
    print(texto_tabela([a, b]))
    tab = equivalentes_tabela(a, b)
    nomes = variaveis(a, b)
    if not tab:
        for v in valoracoes(nomes):
            if avaliar(a, v) != avaliar(b, v):
                cont = ", ".join(f"{n}={'V' if v[n] else 'F'}" for n in nomes)
                print(f"Contraexemplo: com {cont}, A={'V' if avaliar(a, v) else 'F'} e "
                      f"B={'V' if avaliar(b, v) else 'F'}.")
                break
    print("\n══ CONCLUSÃO ══")
    print(f"  Álgebra:        {'A ≡ B (provado)' if alg else 'inconclusivo / não provou'}")
    print(f"  Tabela-verdade: {'A ≡ B' if tab else 'A NÃO é equivalente a B'}")
    if alg and not tab:
        print("  ⚠ Inconsistência entre os métodos — há um bug no programa!")
    return tab


# ======================================================================
#  (ii)/(iii) FNC e FND
# ======================================================================
def comando_forma(txt, forma):
    f = parse(txt)
    nome = "FNC (Forma Normal Conjuntiva)" if forma == "fnc" else "FND (Forma Normal Disjuntiva)"
    print(f"\nSentença: {fmt(f)}\n\n══ {nome} — passos ══")
    res, passos = normalizar(f, forma)
    mostrar_passos(passos)
    ok = equivalentes_tabela(f, res)
    print(f"\nResultado: {fmt(res)}")
    print(f"Conferência por tabela-verdade (original ≡ resultado): {'OK' if ok else 'FALHOU'}")
    return res


# ======================================================================
#  (iv) SAT solver (DPLL) sobre a FNC
# ======================================================================
def para_clausulas(f):
    """FNC -> lista de cláusulas; cada cláusula = frozenset de literais (nome, positivo)."""
    def lit(x):
        if isinstance(x, Var):
            return (x.nome, True)
        if isinstance(x, Not) and isinstance(x.arg, Var):
            return (x.arg.nome, False)
        raise ValueError(f"não é literal: {fmt(x)}")

    def clausula(c):
        if isinstance(c, Const):          # ⊥ sozinho = cláusula vazia
            return frozenset() if not c.valor else None
        if isinstance(c, Or):
            return frozenset(lit(a) for a in c.args)
        return frozenset([lit(c)])

    if isinstance(f, Const):
        return [] if f.valor else [frozenset()]
    partes = f.args if isinstance(f, And) else (f,)
    return [clausula(c) for c in partes]


def _fl(l):
    return l[0] if l[1] else "~" + l[0]


def _fc(c):
    return "{" + ", ".join(sorted(_fl(l) for l in c)) + "}" if c else "{}"


def _reduzir(clausulas, atrib):
    """Aplica a atribuição parcial; None se surgir cláusula vazia (conflito)."""
    novas = []
    for c in clausulas:
        if any(atrib.get(n) == s for n, s in c if n in atrib):
            continue                                   # cláusula satisfeita
        resto = frozenset(l for l in c if l[0] not in atrib)
        if not resto:
            return None
        novas.append(resto)
    return novas


def dpll(clausulas, atrib, log=lambda s: None, nivel=0):
    """DPLL: propagação unitária + literal puro + decisão com backtracking."""
    ind = "    " * nivel
    while True:
        red = _reduzir(clausulas, atrib)
        if red is None:
            log(f"{ind}✗ cláusula vazia (conflito)")
            return None
        if not red:
            log(f"{ind}✓ todas as cláusulas satisfeitas")
            return atrib
        uni = next((c for c in red if len(c) == 1), None)
        if uni:
            (n, s), = uni
            atrib[n] = s
            log(f"{ind}• unitária {_fc(uni)} ⇒ {n} = {'V' if s else 'F'}")
            continue
        lits = set().union(*red)
        puro = next((l for l in sorted(lits) if (l[0], not l[1]) not in lits), None)
        if puro:
            atrib[puro[0]] = puro[1]
            log(f"{ind}• literal puro {_fl(puro)} ⇒ {puro[0]} = {'V' if puro[1] else 'F'}")
            continue
        break
    menor = min(red, key=len)
    n = sorted(menor)[0][0]
    for valor in (True, False):
        novo = dict(atrib)
        novo[n] = valor
        log(f"{ind}? decisão {n} = {'V' if valor else 'F'}")
        r = dpll(red, novo, log, nivel + 1)
        if r is not None:
            return r
        log(f"{ind}↩ backtrack")
    return None


def resolver_sat(f, verbose=True):
    """Gera a FNC (ii) e roda o DPLL. Devolve (satisfativel, valoracao_completa|None)."""
    forma, passos = fnc(f)
    clausulas = para_clausulas(forma)
    if verbose:
        print(f"\nFNC (de (ii)): {fmt(forma)}")
        print("Cláusulas:", "  ".join(_fc(c) for c in clausulas) if clausulas else "(nenhuma)")
        print("\nTrace do DPLL:")
    log = (lambda s: print("  " + s)) if verbose else (lambda s: None)
    modelo = dpll(clausulas, {}, log)
    if modelo is None:
        return False, None
    completo = {n: modelo.get(n, False) for n in variaveis(f)}
    return True, completo


def comando_sat(txt):
    f = parse(txt)
    print(f"\nSentença: {fmt(f)}")
    sat, modelo = resolver_sat(f)
    print("\n══ RESULTADO ══")
    if sat:
        desc = ", ".join(f"{n}={'V' if v else 'F'}" for n, v in modelo.items())
        print(f"SATISFATÍVEL. Valoração: {desc}")
        print(f"Conferência na sentença original: {'V' if avaliar(f, modelo) else 'F'}  (esperado V)")
    else:
        print("INSATISFATÍVEL (contradição): nenhuma valoração torna a sentença verdadeira.")
    return sat


# ======================================================================
#  Interface
# ======================================================================
def menu():
    print("═" * 60 + "\n  Questão 1 — Lógica Proposicional\n" + "═" * 60)
    print("Sintaxe: ~ (não)  & (e)  v (ou)  -> (implica)  <-> (se e somente se)")
    print("Variáveis em maiúsculas (P, Q, R...). Ex.: (P -> Q) & ~R\n")
    while True:
        print("\n1) Equivalência de duas sentenças   2) FNC   3) FND   4) SAT   0) Sair")
        op = input("Opção: ").strip()
        try:
            if op == "1":
                comando_equiv(input("Sentença A: "), input("Sentença B: "))
            elif op == "2":
                comando_forma(input("Sentença: "), "fnc")
            elif op == "3":
                comando_forma(input("Sentença: "), "fnd")
            elif op == "4":
                comando_sat(input("Sentença: "))
            elif op == "0":
                break
        except ErroSintaxe as e:
            print(f"Erro de sintaxe: {e}")


def main_q1(argv=None):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description="Questão 1 — equivalência, FNC, FND e SAT")
    sub = ap.add_subparsers(dest="cmd")
    p = sub.add_parser("equiv"); p.add_argument("a"); p.add_argument("b")
    for c in ("fnc", "fnd", "sat"):
        sub.add_parser(c).add_argument("f")
    args = ap.parse_args(argv)
    try:
        if args.cmd == "equiv":
            comando_equiv(args.a, args.b)
        elif args.cmd in ("fnc", "fnd"):
            comando_forma(args.f, args.cmd)
        elif args.cmd == "sat":
            comando_sat(args.f)
        else:
            menu()
    except ErroSintaxe as e:
        print(f"Erro de sintaxe: {e}")
        sys.exit(1)


# ======================================================================
#  QUESTÃO 2
# ======================================================================
# ======================================================================
#  (i) TRADUÇÃO: português -> lógica proposicional
# ======================================================================
LETRAS = "PQRSTUVWXYZABCDEFGHIJKLMNO"


def _limpar(s: str) -> str:
    s = s.strip().lower()
    s = re.sub(r"[.!?;]+$", "", s).strip()
    return re.sub(r"\s+", " ", s)


def _bin(op, partes):
    f = partes[0]
    for p in partes[1:]:
        f = op((f, p))
    return f


class Tradutor:
    """
    Tradutor baseado em regras para sentenças em português.
    Reconhece: se..então / se..,.. / A se B / somente se / se e somente se (sse) /
               e, mas / ou, ou..ou (exclusivo) / nem..nem / não, não é verdade que...
    Frases ATÔMICAS iguais (após minúsculas e sem pontuação) recebem a mesma letra.
    """

    def __init__(self):
        self.atomos: dict[str, str] = {}
        self.avisos: list[str] = []

    def letra(self, texto: str) -> Var:
        if texto not in self.atomos:
            if len(self.atomos) >= len(LETRAS):
                raise ValueError("Átomos demais")
            self.atomos[texto] = LETRAS[len(self.atomos)]
        return Var(self.atomos[texto])

    def sentenca(self, s: str):
        s = _limpar(s)
        # negação de toda a sentença (escopo amplo)
        for pref in ("não é verdade que ", "não é o caso que ", "é falso que ", "não é fato que "):
            if s.startswith(pref):
                return Not(self.sentenca(s[len(pref):]))
        # bicondicional
        m = re.split(r"\s+(?:se e somente se|sse|se, e somente se)\s+", s, maxsplit=1)
        if len(m) == 2:
            return Iff(self.sentenca(m[0]), self.sentenca(m[1]))
        # condicionais
        cond = r"(?:se|caso|quando|sempre que)"
        m = re.match(rf"^{cond}\s+(.+?),?\s+então\s+(.+)$", s)
        if m:
            return Imp(self.sentenca(m.group(1)), self.sentenca(m.group(2)))
        m = re.match(rf"^{cond}\s+(.+?),\s+(.+)$", s)
        if m:
            return Imp(self.sentenca(m.group(1)), self.sentenca(m.group(2)))
        m = re.match(r"^(.+?),\s*então\s+(.+)$", s)
        if m:
            return Imp(self.sentenca(m.group(1)), self.sentenca(m.group(2)))
        m = re.match(r"^(.+?)\s+(?:somente se|apenas se|só se)\s+(.+)$", s)
        if m:
            return Imp(self.sentenca(m.group(1)), self.sentenca(m.group(2)))
        m = re.match(r"^(.+?)\s+implica(?: que)?\s+(.+)$", s)
        if m:
            return Imp(self.sentenca(m.group(1)), self.sentenca(m.group(2)))
        m = re.match(rf"^(.+?),?\s+(?:se|caso|desde que|sempre que|quando)\s+(.+)$", s)
        if m and not s.startswith("se "):
            return Imp(self.sentenca(m.group(2)), self.sentenca(m.group(1)))
        # nem ... nem ...
        m = re.match(r"^nem\s+(.+?)\s+nem\s+(.+)$", s)
        if m:
            return And((Not(self.sentenca(m.group(1))), Not(self.sentenca(m.group(2)))))
        m = re.match(r"^(não .+?)\s+nem\s+(.+)$", s)
        if m:
            return And((self.sentenca(m.group(1)), Not(self.sentenca(m.group(2)))))
        # ou (e "ou ... ou ..." exclusivo)
        excl = s.startswith("ou ")
        t = re.sub(r"^ou\s+", "", s)
        partes = re.split(r"\s*,?\s+ou\s+", t)
        if len(partes) > 1:
            fs = [self.sentenca(p) for p in partes]
            if re.search(r"\s(?:e|mas)\s", t):
                self.avisos.append(f"'{s}': mistura 'e' com 'ou'; assumi que 'e' liga mais forte que 'ou'.")
            if excl and len(fs) == 2:
                self.avisos.append(f"'{s}': 'ou...ou' lido como disjunção EXCLUSIVA: (A v B) & ~(A & B).")
                return And((Or((fs[0], fs[1])), Not(And((fs[0], fs[1])))))
            return _bin(Or, fs)
        # e / mas
        partes = re.split(r"\s*,?\s+(?:e|mas|porém|além disso)\s+", s)
        if len(partes) > 1:
            return _bin(And, [self.sentenca(p) for p in partes])
        # negação simples
        if s.startswith("não "):
            return Not(self.sentenca(s[4:]))
        if " não " in s:
            return Not(self.sentenca(s.replace(" não ", " ", 1)))
        # átomo
        if re.match(r"^(?:se|caso|quando)\s", s):
            self.avisos.append(f"'{s}': parece condicional sem 'então' nem vírgula; tratada como átomo.")
        return self.letra(s)


_MARCA_CONCL = re.compile(r"^(?:logo|portanto|assim|então|consequentemente|conclusão|conclusao|∴)\s*[:,]?\s*(.*)$", re.I)
_MARCA_PREM = re.compile(r"^premissa(?:\s*\d+)?\s*:\s*(.*)$", re.I)


def separar_argumento(texto: str):
    """Devolve (lista_de_premissas, conclusão) como textos."""
    sents = []
    for linha in texto.splitlines():
        linha = linha.strip()
        if linha:
            sents += [p.strip() for p in re.split(r"(?<=[.!?;])\s+", linha) if p.strip()]
    prem, concl = [], None
    for s in sents:
        m = _MARCA_CONCL.match(s)
        if m and m.group(1):
            concl = m.group(1)
            continue
        m = _MARCA_PREM.match(s)
        prem.append(m.group(1) if m else s)
    if concl is None and prem:
        concl = prem.pop()
    if concl is None:
        raise ValueError("Não encontrei a conclusão do argumento.")
    return prem, concl


def traduzir_argumento(texto: str):
    prem, concl = separar_argumento(texto)
    t = Tradutor()
    fp = [t.sentenca(p) for p in prem]
    fc = t.sentenca(concl)
    return fp, fc, t


def parse_formal(texto: str):
    """'P -> Q; P |- Q'  (separadores ; ou ,  —  conclusão após |-  ⊢  ∴)."""
    partes = re.split(r"\|-|⊢|∴|/", texto, maxsplit=1)
    if len(partes) != 2:
        raise ErroSintaxe("Use:  premissa1; premissa2 |- conclusão")
    prem = [parse(p) for p in re.split(r"[;,]", partes[0]) if p.strip()]
    return prem, parse(partes[1])


# ======================================================================
#  (ii) DEDUÇÃO NATURAL (MP, MT, SH, SD, I&, E&)
# ======================================================================
def _subformulas(f):
    yield f
    if isinstance(f, Not):
        yield from _subformulas(f.arg)
    elif isinstance(f, (And, Or)):
        for a in f.args:
            yield from _subformulas(a)
    elif isinstance(f, Imp):
        yield from _subformulas(f.ant); yield from _subformulas(f.cons)
    elif isinstance(f, Iff):
        yield from _subformulas(f.esq); yield from _subformulas(f.dir)


def deduzir(premissas, conclusao, permitir_dn=False):
    """
    Busca por fecho (forward chaining) com as 6 regras. I& só é aplicada para montar
    conjunções que aparecem no problema (evita explosão). Devolve a prova ou None.
    permitir_dn=True acrescenta a Dupla Negação (regra EXTRA, fora das 6 da lista).
    """
    conhecidas, ordem, st = {}, [], {"mudou": False}

    def add(f, regra, refs):
        if f not in conhecidas:
            conhecidas[f] = (regra, refs)
            ordem.append(f)
            st["mudou"] = True

    for p in premissas:
        add(p, "Premissa", [])
    todas = [s for f in list(premissas) + [conclusao] for s in _subformulas(f)]
    alvos_and = {s for s in todas if isinstance(s, And)}
    desejadas = set()
    for s in todas:
        if isinstance(s, Or) and len(s.args) == 2:
            desejadas |= {Not(s.args[0]), Not(s.args[1])}
        if isinstance(s, Imp):
            desejadas.add(Not(s.cons))

    while conclusao not in conhecidas:
        st["mudou"] = False
        for f in list(ordem):
            if isinstance(f, And):
                for a in f.args:
                    add(a, "E&", [f])
            elif isinstance(f, Imp):
                if f.ant in conhecidas:
                    add(f.cons, "MP", [f, f.ant])
                if Not(f.cons) in conhecidas:
                    add(Not(f.ant), "MT", [f, Not(f.cons)])
                for g in list(ordem):
                    if isinstance(g, Imp) and g.ant == f.cons and f.ant != g.cons:
                        add(Imp(f.ant, g.cons), "SH", [f, g])
            elif isinstance(f, Or) and len(f.args) == 2:
                a, b = f.args
                if Not(a) in conhecidas:
                    add(b, "SD", [f, Not(a)])
                if Not(b) in conhecidas:
                    add(a, "SD", [f, Not(b)])
            if permitir_dn and isinstance(f, Not) and isinstance(f.arg, Not):
                add(f.arg.arg, "DN", [f])
        for alvo in alvos_and:
            if all(a in conhecidas for a in alvo.args):
                add(alvo, "I&", list(alvo.args))
        if permitir_dn:
            for w in desejadas:
                if isinstance(w, Not) and isinstance(w.arg, Not) and w.arg.arg in conhecidas:
                    add(w, "DN", [w.arg.arg])
        if not st["mudou"]:
            return None

    # extrai só o necessário, numerando as linhas
    linhas, num = [], {}
    for p in premissas:
        if p not in num:
            linhas.append((p, "Premissa", []))
            num[p] = len(linhas)

    def visita(f):
        if f in num:
            return
        regra, refs = conhecidas[f]
        for r in refs:
            visita(r)
        linhas.append((f, regra, refs))
        num[f] = len(linhas)

    visita(conclusao)
    return [(i + 1, f, regra, [num[r] for r in refs]) for i, (f, regra, refs) in enumerate(linhas)]


def mostrar_prova(prova):
    larg = max(len(fmt(f)) for _, f, _, _ in prova)
    for i, f, regra, refs in prova:
        just = regra + (" " + ",".join(map(str, refs)) if refs else "")
        print(f"  {i:>2}. {fmt(f):<{larg}}    {just}")


def comando_deducao(premissas, conclusao):
    print("\n══ (ii) DEDUÇÃO NATURAL — regras: MP, MT, SH, SD, I&, E& ══")
    prova = deduzir(premissas, conclusao)
    if prova:
        mostrar_prova(prova)
        print(f"\n  ✓ Argumento VÁLIDO: a conclusão {fmt(conclusao)} foi derivada das premissas.")
        return True
    prova_dn = deduzir(premissas, conclusao, permitir_dn=True)
    if prova_dn:
        print("  Com as 6 regras da lista NÃO foi possível derivar a conclusão.")
        print("  Mas ela sai se acrescentarmos a Dupla Negação (DN — regra EXTRA, fora da lista):\n")
        mostrar_prova(prova_dn)
        print("\n  ✓ Argumento VÁLIDO (usando DN além das 6 regras).")
        return True
    print("  ✗ Não consegui derivar a conclusão com as 6 regras.")
    print("  Atenção: isso NÃO prova que o argumento é inválido — esse conjunto de regras")
    print("  é incompleto (sem prova condicional, redução ao absurdo etc.).")
    print("  A decisão definitiva vem de (iii).")
    return False


# ======================================================================
#  (iii) CONSEQUÊNCIA LÓGICA — os 2 teoremas
# ======================================================================
def conjuncao(fs):
    if not fs:
        return Const(True)
    return _bin(And, list(fs))


def _mostrar_tabela(colunas, rotulos, nomes):
    if len(nomes) <= 6:
        print(texto_tabela(colunas, nomes, rotulos))
    else:
        print(f"  (tabela com {2 ** len(nomes)} linhas omitida; verificação feita linha a linha)")


def comando_consequencia(premissas, conclusao):
    nomes = variaveis(*premissas, conclusao)
    conj = conjuncao(premissas)
    rot_base = [f"P{i+1}: {fmt(p)}" for i, p in enumerate(premissas)] + [f"Concl.: {fmt(conclusao)}"]
    base = list(premissas) + [conclusao]

    # Teorema 1
    t1 = Imp(conj, conclusao)
    print("\n══ (iii) CONSEQUÊNCIA LÓGICA ══")
    print("\n  Teorema 1:  {P1..Pn} ⊨ Q  sse  (P1 & ... & Pn) → Q  é TAUTOLOGIA")
    print(f"  Fórmula: {fmt(t1)}\n")
    _mostrar_tabela(base + [t1], rot_base + ["(P1&...&Pn) → Q"], nomes)
    linhas1 = [v for v in valoracoes(nomes) if not avaliar(t1, v)]
    v1 = not linhas1
    print(f"\n  → {'É tautologia (todas as linhas V)' if v1 else 'NÃO é tautologia'}"
          f"  ⇒  argumento {'VÁLIDO' if v1 else 'INVÁLIDO'} pelo Teorema 1.")

    # Teorema 2
    t2 = And((conj, Not(conclusao)))
    print("\n  Teorema 2:  {P1..Pn} ⊨ Q  sse  P1 & ... & Pn & ~Q  é INSATISFATÍVEL")
    print(f"  Fórmula: {fmt(t2)}\n")
    _mostrar_tabela(base + [t2], rot_base + ["P1&...&Pn&~Q"], nomes)
    linhas2 = [v for v in valoracoes(nomes) if avaliar(t2, v)]
    v2 = not linhas2
    print(f"\n  → {'É contradição (todas as linhas F)' if v2 else 'É satisfatível (alguma linha V)'}"
          f"  ⇒  argumento {'VÁLIDO' if v2 else 'INVÁLIDO'} pelo Teorema 2.")
    # conferência com o SAT solver da Questão 1
    forma, _ = fnc(t2)
    sat = dpll(para_clausulas(forma), {}) is not None
    print(f"  (Conferência com o SAT solver da Questão 1: P1&...&Pn&~Q é "
          f"{'satisfatível' if sat else 'insatisfatível'}.)")

    print("\n══ CONCLUSÃO ══")
    if v1 and v2:
        print("  ✓ ARGUMENTO VÁLIDO (conclusão é consequência lógica das premissas).")
    elif not v1 and not v2:
        v = linhas1[0]
        cont = ", ".join(f"{n}={'V' if v[n] else 'F'}" for n in nomes)
        print("  ✗ ARGUMENTO INVÁLIDO.")
        print(f"  Contraexemplo: com {cont}, todas as premissas são V e a conclusão é F.")
    else:
        print("  ⚠ Os dois teoremas discordaram — há um bug no programa!")
    return v1 and v2


# ======================================================================
#  Exemplos e interface
# ======================================================================
EXEMPLOS = {
    1: "Se chove, então a rua fica molhada.\nChove.\nLogo, a rua fica molhada.",
    2: "Se estudo, então passo na prova.\nNão passo na prova.\nPortanto, não estudo.",
    3: ("Se o time treina, então o time joga bem.\nSe o time joga bem, então o time vence.\n"
        "Se o time treina, então o time vence."),
    4: "Chove ou faz sol.\nNão chove.\nLogo, faz sol.",
    5: "Se chove, então a rua fica molhada.\nA rua fica molhada.\nLogo, chove.",
}


def processar(premissas, conclusao, tradutor=None):
    print("\n══ ARGUMENTO NA LINGUAGEM FORMAL ══")
    for i, p in enumerate(premissas, 1):
        print(f"  P{i}: {fmt(p)}")
    print(f"  ∴  {fmt(conclusao)}")
    comando_deducao(premissas, conclusao)
    comando_consequencia(premissas, conclusao)


def tela_traducao(texto):
    fp, fc, t = traduzir_argumento(texto)
    prem_txt, concl_txt = separar_argumento(texto)
    print("\n══ (i) TRADUÇÃO PARA A LÓGICA PROPOSICIONAL ══")
    print("  Legenda:")
    for frase, letra in t.atomos.items():
        print(f"    {letra} = \"{frase}\"")
    print("  Premissas:")
    for i, (txt, f) in enumerate(zip(prem_txt, fp), 1):
        print(f"    P{i}: {_limpar(txt)}   ⟹   {fmt(f)}")
    print(f"  Conclusão: {_limpar(concl_txt)}   ⟹   {fmt(fc)}")
    for a in t.avisos:
        print(f"  ⚠ {a}")
    return fp, fc


def ler_multilinha():
    print("Digite o argumento (uma sentença por linha; a conclusão começa com 'Logo,' ou 'Portanto,').")
    print("Termine com uma linha em branco:")
    linhas = []
    while True:
        try:
            l = input()
        except EOFError:
            break
        if not l.strip():
            if linhas:
                break
            continue
        linhas.append(l)
    return "\n".join(linhas)


def main_q2(argv=None):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description="Questão 2 — tradução, dedução natural e consequência lógica")
    ap.add_argument("arquivo", nargs="?", help="arquivo .txt com o argumento em português")
    ap.add_argument("--exemplo", type=int, choices=sorted(EXEMPLOS))
    ap.add_argument("--formal", help='argumento já formal: "P -> Q; P |- Q"')
    a = ap.parse_args(argv)
    try:
        if a.formal:
            fp, fc = parse_formal(a.formal)
        else:
            if a.exemplo:
                texto = EXEMPLOS[a.exemplo]
                print(texto)
            elif a.arquivo:
                texto = open(a.arquivo, encoding="utf-8").read()
            else:
                texto = ler_multilinha()
            fp, fc = tela_traducao(texto)
            if sys.stdin.isatty() and not (a.exemplo or a.arquivo):
                r = input("\nA tradução está correta? [Enter = sim | ou digite a versão formal "
                          "'P -> Q; P |- Q']: ").strip()
                if r:
                    fp, fc = parse_formal(r)
        processar(fp, fc)
    except (ErroSintaxe, ValueError) as e:
        print(f"Erro: {e}")
        sys.exit(1)


# ======================================================================
#  FRONT END (interface web local)
# ======================================================================
_trava = threading.Lock()


def executar(d: dict) -> str:
    """Roda a ação pedida pela página e devolve tudo que o programa imprimiria."""
    buf = io.StringIO()
    acao = d.get("acao")
    with _trava, contextlib.redirect_stdout(buf):
        try:
            if acao == "equiv":
                comando_equiv(d["a"], d["b"])
            elif acao in ("fnc", "fnd"):
                comando_forma(d["a"], acao)
            elif acao == "sat":
                comando_sat(d["a"])
            elif acao in ("traduzir", "analisar"):
                formal = (d.get("formal") or "").strip()
                if formal:
                    fp, fc = parse_formal(formal)
                else:
                    if not (d.get("texto") or "").strip():
                        raise ValueError("Digite o argumento em português (ou a versão formal).")
                    fp, fc = tela_traducao(d["texto"])
                if acao == "analisar":
                    processar(fp, fc)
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
        html = PAGINA.replace("__EXEMPLOS__", json.dumps(EXEMPLOS, ensure_ascii=False))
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


def main_app():
    porta = porta_livre()
    srv = ThreadingHTTPServer(("127.0.0.1", porta), Handler)
    url = f"http://127.0.0.1:{porta}"
    print(f"Lógica — Lista 2 rodando em {url}\n(feche esta janela ou pressione Ctrl+C para encerrar)", flush=True)
    threading.Timer(0.6, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


# ======================================================================
#  TESTES AUTOMÁTICOS
# ======================================================================
def rodar_testes():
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


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    cmd = sys.argv[1] if len(sys.argv) > 1 else "web"
    resto = sys.argv[2:]
    if cmd == "web":
        main_app()
    elif cmd == "q1":
        main_q1(resto)
    elif cmd == "q2":
        main_q2(resto)
    elif cmd == "testes":
        rodar_testes()
    else:
        print(__doc__)


if __name__ == "__main__":
    main()
