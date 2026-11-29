# -*- coding: utf-8 -*-
"""
questao1.py — Questão 1 da Lista 2 (Lógica, AB2, 2026.2)

(i)   Equivalência de duas sentenças: algebricamente (com a tabela de equivalências)
      e por tabela-verdade.
(ii)  Forma Normal Conjuntiva (FNC) com passos justificados.
(iii) Forma Normal Disjuntiva (FND) com passos justificados.
(iv)  Satisfatibilidade da FNC de (ii) com um SAT solver (DPLL).

Uso:
    python questao1.py                       # menu interativo
    python questao1.py equiv "P -> Q" "~P v Q"
    python questao1.py fnc  "P <-> Q"
    python questao1.py fnd  "(P v Q) & ~R"
    python questao1.py sat  "(P -> Q) & P & ~Q"
"""
from __future__ import annotations
import argparse
import sys

from logica_core import *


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


def main(argv=None):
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


if __name__ == "__main__":
    main()
