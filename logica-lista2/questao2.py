# -*- coding: utf-8 -*-
"""
questao2.py — Questão 2 da Lista 2 (Lógica, AB2, 2026.2)

(i)   Traduz um argumento em português para a lógica proposicional.
(ii)  Verifica a validade por DEDUÇÃO NATURAL com as 6 regras da lista:
      MP, MT, SH, SD, I& (introdução do &) e E& (eliminação do &).
(iii) Verifica a validade por CONSEQUÊNCIA LÓGICA com os 2 teoremas:
        T1: {P1,...,Pn} ⊨ Q   sse   (P1 & ... & Pn) → Q  é tautologia
        T2: {P1,...,Pn} ⊨ Q   sse   P1 & ... & Pn & ~Q   é insatisfatível (contradição)

Uso:
    python questao2.py                       # modo interativo (digite o argumento)
    python questao2.py argumento.txt         # lê o argumento de um arquivo
    python questao2.py --exemplo 1           # usa um exemplo embutido (1 a 5)
    python questao2.py --formal "P -> Q; P |- Q"   # já na linguagem formal
"""
from __future__ import annotations
import argparse
import re
import sys

from logica_core import *
from questao1 import fnc, para_clausulas, dpll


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


def main(argv=None):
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


if __name__ == "__main__":
    main()
