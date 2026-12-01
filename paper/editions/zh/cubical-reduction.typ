#import "../../math/notation.typ": Path, kan
#import "../../math/formulas.typ": cubicalBoundaryPeak, cubicalEmptyFaceSequence

= 全局归约与局部判断 <cubical-directed-reduction>

@cubical-calculus 的等式是带类型表达式的同余。讨论定向归约时，固定一套带 Church 标注的原始项。绑定名可改名，维与面按各自的相对代数比较。取已列构造、端点、系统、Kan 及主切计算规则的相容闭包。允许在绑定体内计算，也允许在对应限制上下文中计算系统分支。判断等式用于定型和验证规则前提。作为归约步的等式必须是指定的计算规则。局部性仍用于定型及等式判断。下文的原始归约指此关系。@cchm

== 非零面上的分歧

*命题。* 原始归约在非零面上的判断中也不合流。加入通常的收缩型 $eta$ 规则后，反例仍成立。

*证明。* 取 $x,y:bb(N)$ 与 $p:Path^(k)(bb(N), x, y)$，扩张一个维 $i$，再限制到 $(i=0) or (i=1)$。记此上下文为 $Gamma$。两个分支都是真子面，交为零面。下式的两个项在 $Gamma$ 中均有类型 $bb(N)$。
#cubicalBoundaryPeak

$u$ 的分支在交面上由空覆盖局部性相容。在第一个面上，系统求值与路径端点规则都给出 $x$。在第二个面上，两者都给出 $y$。由局部性得 $u equiv v$。将 $u$ 弱化到 $Gamma . k$ 作为常值路径体，经转换可把两端都标为 $v$。应用头的类型数据包含这一端点。将该头切入路径抽象并取维 $0$，既可按 $beta$ 归约到 $u$，也可按端点规则归约到 $v$。

在 $Gamma$ 中两个分支面都未达到顶元，因此系统没有分支归约，其负载也都是变量。$v$ 的主路径是变量，$i$ 在 $Gamma$ 中也不等于任何一个端点，因为两个分支对 $i$ 的赋值不同。故 $v$ 无 $beta$ 或端点归约。两项都是不可再归约的带标注原式，且并不相同，所以分歧没有共同后继。$square$

此分歧还可出现在无外层面限制的上下文中。以类型变量 $A:cal(U)$ 代替 $bb(N)$，取 $x,y:A$、$p:Path^(k) A x y$ 与维 $i$。令 $psi=(i=0) or (i=1)$，在 $psi$ 上如前构造 $u,v,q$。其中 $v=p(i)$ 也可在未限制的上下文中定义。取新鲜维 $j$ 考虑 $kan^(j) A[psi mapsto q(0)]v$。初值与侧面在 $psi$ 上判断相等。两种侧面归约分别产生以 $u$ 和 $v$ 为侧面的组合。外层的 $psi$ 未达到顶元，而 $A$ 是变量，所以全体面规则与按类型形状的组合规则都不适用。侧面里的两项仍不可再归约，所得组合因而是两个不同的不可归约项。

*修正规则的必要条件。* 设一个可靠的带类型归约对所有判断相等的标注选择保留路径 $beta$ 和端点两步。那么，它在固定类型上的合流性等价于每对判断相等的项 $u equiv v$ 都可汇合。正向以 $u$ 为常值路径体、$v,v$ 为标注端点，并在 $0$ 处应用。合流性使两步所得的 $u,v$ 汇合。反向由归约的可靠性得到任意两个归约后继判断相等，再用假设。若还有强正规化，正规式便是判断等式的完全不变量。这一条件涉及任意判断等式，而不仅是主切的句法重叠。

== 零面上的无限归约

*命题。* 原始相容归约不是强正规化的。仅用函数 $beta$ 已有反例。

*证明。* 在 $Gamma . 0$ 中，空覆盖把任意作用域正确的表达式定为任意已良构类型。下式的所有应用都标注主类型 $bb(N) arrow bb(N)$。这样，$M$ 体中用作函数的变量与作为实参的 $M$ 都能取得各自所需的类型。
#cubicalEmptyFaceSequence

在 $M$ 体中以 $M$ 替换 $x$，得到 $t_0 arrow t_1$。对每个 $n$，在 $t_n$ 最右边的 $t_0$ 副本处执行同一个收缩，得到 $t_(n+1)$。各项在零面上都具有类型 $bb(N)$，大小严格增加。将 $t_0$ 放入由 $1 mapsto 0$ 和 $0 mapsto t_0$ 组成的系统，交面相容性来自空覆盖局部性。该系统在 $Gamma$ 中有类型 $bb(N)$，沿其零面分支归约便在非零的外层上下文中得到同一无限序列。$square$ @cchm

== 沿各面分量选取系统分支

给定面约束，把它写成由相容端点合取组成的无冗余析取，并将每个合取 $c$ 视为一个限制上下文。若 $phi_1,dots,phi_m$ 覆盖该约束，则至少一个 $phi_j$ 在 $c$ 上是全体面。代入 $c$ 的端点后，各 $phi_j$ 的析取在其余自由面格中为顶元，而析取正规形中的顶元需要空合取。这个空合取来自某个 $phi_j$。若有两个全体面分支，它们的限制由交面前提相等。固定 $c$ 后逐个遍历外层系统节点，深度严格下降，因此终止。每次选定的叶由全体面规则在 $c$ 上等于上一级，故其判断等价类与选择无关。在新合取上重复此论证，可以把结论传到细分后的覆盖。

对上述分歧，$u$ 在各分量上的叶为 $x,y$，$v$ 在相同的分量上由端点规则归约到同一对项。零约束没有分量，可由空族表示，无需访问任何分支。这在局部呈现上化解了两个具体的反例。完整的定向演算还需要在所有构造和替换下表示这些带类型的分量族，并证明其与计算相互作用时的终止性。Sterling 与 Angiuli 的笛卡尔立方类型论无归约正规化定理使用稳定化中性项，处理相似的维替换所引起的可归约性变化。@sterling-angiuli

#include "cubical-faces.typ"
#include "cubical-dependent-descent.typ"
#include "cubical-dimension-substitution.typ"
#include "cubical-kan.typ"
#include "cubical-kan-decomposition.typ"
#include "cubical-guard-comparison.typ"
#include "cubical-type-skeletons.typ"
#include "cubical-type-inversion.typ"
#include "cubical-computable-instances.typ"
#include "cubical-witnesses.typ"
#include "cubical-renaming-gluing.typ"
#include "cubical-realignment.typ"
#include "cubical-glue-witnesses.typ"
#include "cubical-residuals.typ"
#include "cubical-nat-witnesses.typ"
#include "cubical-natural-rank.typ"
#include "cubical-reflection.typ"
#include "cubical-neutral-codes.typ"
#include "cubical-witness-smallness.typ"
#include "cubical-ranked-dispatch.typ"
#include "cubical-structural-conversion.typ"
#include "cubical-dependent-composition-frames.typ"
#include "cubical-coherent-cast-composition.typ"
#include "cubical-composition-classifier.typ"
#include "cubical-finite-witnesses.typ"
#include "cubical-opaque-composition.typ"
#include "cubical-readback.typ"
#include "cubical-universe-free-normalization.typ"
#include "cubical-predicative-displays.typ"
#include "cubical-effective-interpreter.typ"
#include "cubical-shell-totality.typ"
#include "cubical-russell-normalization.typ"
#include "cubical-universe-endpoint-overlap.typ"
#include "cubical-universe-line-comparison.typ"
#include "cubical-canonical-display-rigidity.typ"

#include "cubical-universe-system-descent.typ"
#include "cubical-eliminator-comparison.typ"
#include "cubical-derivation-coherence.typ"
#include "cubical-normal-codes.typ"
#include "cubical-ready-certificates.typ"
#include "cubical-scheduled-fields.typ"
#include "cubical-checked-kan-judgements.typ"
#include "cubical-recursive-dependent-cuts.typ"
#include "cubical-boundary-normalization.typ"
#include "cubical-masked-wall-compilation.typ"
#include "cubical-recursive-local-systems.typ"
#include "cubical-open-system-cuts.typ"
#include "cubical-value-selected-families.typ"
#include "cubical-open-nat-reduction.typ"
#include "cubical-higher-recursion.typ"
#include "cubical-certified-path-computation.typ"
#include "cubical-ground-constructors.typ"
#include "cubical-open-circle-records.typ"
#include "cubical-glue-equivalence-data.typ"
#include "cubical-open-circle-functions.typ"
#include "cubical-type-checking.typ"
#include "cubical-mixed-confluence.typ"
#include "cubical-first-order-conversion.typ"
#include "cubical-dependent-vector-checking.typ"
#include "cubical-mixed-path-systems.typ"
#include "cubical-local-path-cuts.typ"
#include "cubical-checked-kan.typ"
#include "cubical-nat-product-kan.typ"
#include "cubical-glue-circle-kernels.typ"
#include "cubical-line-equivalence.typ"
#include "cubical-coded-glue.typ"
#include "cubical-glue-sections.typ"
#include "cubical-presheaf-kan.typ"
#include "cubical-cchm-glue.typ"
#include "cubical-glue-base-change.typ"
#include "cubical-representable-russell.typ"
#include "cubical-russell-decoding.typ"
#include "cubical-universe-fibrancy.typ"
#include "cubical-unglue-and-paths.typ"
#include "cubical-univalence-comparisons.typ"
#include "cubical-relative-equivalence.typ"
#include "cubical-guarded-circle-reduction.typ"
#include "cubical-hereditary-circle.typ"
#include "cubical-dependent-contextual-normalization.typ"
#include "cubical-chart-replication.typ"
#include "cubical-local-dependent-observation.typ"
#include "cubical-observation-normalization.typ"

#include "cubical-observation-towers.typ"
