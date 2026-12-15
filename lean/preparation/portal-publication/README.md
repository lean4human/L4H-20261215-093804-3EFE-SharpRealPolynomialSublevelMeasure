# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős–Herzog–Piranian’s sharp measure bound for real polynomial sublevel sets

## Original statement

    For each admissible polynomial $f$, let $E(f)=\{x\in\mathbb{R}: |f(x)|<1\}$ and let $\lambda(E(f))$ be its Lebesgue measure. Prove that the supremum of $\lambda(E(f))$ over all admissible $f$ is $2\sqrt{2}$.

## Source or original work

    Paul Erdős, Fritz Herzog and George Piranian, “Metric properties of polynomials,” Journal d’Analyse Mathématique 6 (1958), 125–148. DOI 10.1007/BF02790232. §3, Problem 1 and the following unit-interval conjecture, printed p. 131.

## Definitions and assumptions

    The admissible polynomials are the nonconstant monic polynomials $f\in\mathbb{R}[X]$ whose roots, counted with multiplicity, are all real and lie in $[-1,1]$.

## Source attribution

Authors: Paul Erdős, Fritz Herzog, George Piranian

Location: Erdős–Herzog–Piranian (1958), §3, Problem 1, supremum for the unit interval, and the conjecture immediately after it, printed p. 131 (PDF p. 7).

Elbert completed the published proof of the uniform upper bound in 1968 following Part I in 1966. Terence Tao later gave a logarithmic-potential proof. The quadratic with the two endpoints as roots attains the bound.

Previous manuscript commit: `76a05d7228cf6d36e6ce5b38e9f29831d7c5aabe`

## 中文题名

埃尔德什、赫尔佐格和皮拉尼安的实多项式次水平集测度锐上界

## 中文题面

对每个满足假设的多项式 $f$，令 $E(f)=\{x\in\mathbb{R}: |f(x)|<1\}$，用 $\lambda(E(f))$ 表示其勒贝格测度。证明在所有满足假设的 $f$ 中，$\lambda(E(f))$ 的上确界是 $2\sqrt{2}$。

## 中文假设

令 $f\in\mathbb{R}[X]$ 为非常数首一多项式，要求其全部零点均为实数且位于 $[-1,1]$，零点按重数计。

## 中文来源说明

保罗·埃尔德什、弗里茨·赫尔佐格、乔治·皮拉尼安，《多项式的度量性质》，Journal d’Analyse Mathématique 6（1958），第 125–148 页。DOI 10.1007/BF02790232。 第 3 节，问题 1 及紧随其后的单位区间猜想，印刷第 131 页。

## Mathematical value

A restriction on the locations of the roots gives an exact bound on the Lebesgue measure of the strict unit sublevel set. A quadratic with roots at the two endpoints attains the bound.

## 中文价值说明

零点位置受到限制时，严格单位次水平集的勒贝格测度有精确上界。以区间两个端点为零点的二次多项式取得这个上界。
