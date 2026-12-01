#import "../../math/notation.typ": Path, kan
#import "../../math/formulas.typ": cubicalBoundaryPeak, cubicalEmptyFaceSequence

= 大域的簡約と局所判断 <cubical-directed-reduction>

@cubical-calculus の等式は型付き式の合同関係である。有向簡約を考えるため、Church 注釈の付いた生の項を固定する。束縛変数の改名を同一視し、次元と面はそれぞれの相対代数で比較する。先に挙げた構成子、端点、系、Kan 合成、主切の計算規則の適合閉包を取る。束縛子の下でも、各系の枝に対応する制限文脈の中でも簡約を許す。判断的等式は型付けと規則の前提の確認に使う。有向計算規則に指定された等式が簡約ステップになる。局所性は型付けと等式の規則として使う。以下でいう生の簡約はこの関係である。@cchm

== 非零面で分岐する簡約

*命題。* 生の簡約は非零面上の判断でも合流的ではない。通常の収縮向きの $eta$ を加えても同じ反例が成り立つ。

*証明。* $x,y:bb(N)$、$p:Path^(k)(bb(N), x, y)$ を取り、次元 $i$ を導入して $(i=0) or (i=1)$ に制限する。得られる文脈を $Gamma$ とする。両方の枝は真の部分面であり、その交わりは零面である。次の二項は $Gamma$ で型 $bb(N)$ を持つ。
#cubicalBoundaryPeak

$u$ の枝は空被覆による局所性から交わり上で一致する。第一の面では系の計算規則と経路の端点規則により両項は $x$ に等しい。第二の面ではともに $y$ に等しい。よって局所性より $u equiv v$ である。$u$ を $Gamma . k$ に弱めて定数経路の本体とし、変換で両端点を $v$ とできる。経路を適用する頭規則の型データにはその端点が含まれる。次元 $0$ での適用は、経路抽象との主切を $beta$ で簡約すれば $u$、端点規則で簡約すれば $v$ になる。

$Gamma$ ではどちらの枝も頂面に達しないため、系には枝を選ぶ簡約がない。枝の値は変数である。$v$ の主経路も変数であり、$i$ は $Gamma$ ではどちらの端点とも等しくない。二つの面で $i$ の値が異なるからである。したがって $v$ にも $beta$ 簡約や端点簡約はない。二項はともに簡約不能な異なる注釈付きの生の項であり、共通の簡約先を持たない。$square$

外側に面制限のない文脈で、同じ分岐を部分側面に埋め込める。$bb(N)$ の代わりに型変数 $A:cal(U)$ を使い、$x,y:A$、$p:Path^(k) A x y$ と次元 $i$ を取る。$psi=(i=0) or (i=1)$ として、その制限上で上と同様に $u,v,q$ を作る。$v=p(i)$ は制限前の文脈でも定義される。新しい次元 $j$ に沿う $kan^(j) A[psi mapsto q(0)]v$ では、初期値と側面が $psi$ 上で一致する。二通りの側面の簡約から、それぞれ $u$ と $v$ を側面とする合成を得る。外側では $psi$ が頂面ではなく、$A$ は型変数であるため、全体面の規則も型別の合成規則も適用されない。側面の二項も簡約不能なので、得られた合成は簡約不能な異なる生の項である。

*修正に必要な条件。* 健全な型付き簡約が、判断的に等しい注釈の任意の選択について経路の $beta$ と端点の両規則を残すとする。このとき固定した型での合流性は、判断的に等しい任意の二項 $u equiv v$ が合流できることと同値である。一方向では $u$ を本体、$v,v$ を端点とする定数経路を $0$ で適用し、二つの簡約先 $u,v$ に合流性を使う。逆方向では二つの簡約先が健全性により判断的に等しいため、仮定から合流できる。強正規化も成り立てば、正規形は判断的等しさの完全な不変量になる。したがって、主切の構文上の重なりだけを調べてもこの合流性は得られない。

== 零面での無限簡約列

*命題。* 生の適合簡約は強正規化しない。関数の $beta$ 簡約だけで反例が得られる。

*証明。* $Gamma . 0$ では空被覆により、作用域が正しい任意の式を任意の適格な型で型付けできる。以下の適用にはすべて主型 $bb(N) arrow bb(N)$ を付ける。$M$ の本体で関数として現れる変数や、引数に使う各 $M$ にも、必要な型を与えられる。
#cubicalEmptyFaceSequence

$M$ の本体で $x$ に $M$ を代入すると $t_0 arrow t_1$ となる。各 $t_n$ の一番右の $t_0$ で同じ収縮を行うと $t_(n+1)$ を得る。全項は零面で型 $bb(N)$ を持ち、その大きさは厳密に増加する。枝を $1 mapsto 0$ と $0 mapsto t_0$ とする系でも、この列を零面の枝に埋め込める。交わり上の整合性は空被覆による局所性から従う。系全体は $Gamma$ で型 $bb(N)$ を持つため、外側の面が非零でも、その枝に沿って同じ無限簡約列を得る。$square$ @cchm

== 面の成分ごとに系を解消する

文脈の面制約を、整合する端点条件の連言からなる冗長性のない選言で表す。各連言 $c$ を一つの制限文脈と見なす。$phi_1,dots,phi_m$ が制約を被覆すれば、ある $phi_j$ は $c$ で頂面になる。$c$ の端点を代入すると、残った自由面束でそれらの選言は頂元になるからである。選言正規形で頂元には空連言が必要であり、いずれかの $phi_j$ から来る。二つの枝が頂面なら、その制限は交わりでの整合性により等しい。従って $c$ ごとに外側の系をたどると深さが減少して停止する。全体面の計算規則により選んだ葉は各段階で親と等しいため、選択に依存しない判断的等価類を得る。被覆を細分した場合も、新しい連言上で同じ議論が成り立つ。

上の分岐では $u$ の成分ごとの葉は $x,y$ であり、同じ成分に制限した $v$ は端点規則でこの二項に簡約する。零面には成分がなく、枝を評価せずに空族で表せる。この局所的な表現は二つの具体的な障害を解消する。大域的な有向計算には、すべての構成子と代入の下でこれらの型付き族を表現する方法と、計算との相互作用についての停止性がさらに必要になる。Sterling と Angiuli の Cartesian 立方型理論での簡約によらない正規化は、次元代入で簡約可能性が変わる同様の現象に対して安定化された中立項を用いる。@sterling-angiuli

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
