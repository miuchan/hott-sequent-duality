#import "../../math/notation.typ": *
#import "../../math/formulas.typ": nestedPolynomialFormula, sphereTower

= 高阶归纳类型的扩展 <higher-inductive-types>

== 从签名生成归纳规则 <hit-signature-rules>

输入取 Kaposi 与 Kovács 的高阶归纳–归纳签名。签名 $Xi$ 是外部参数上下文 $Gamma$ 上的有限声明望远镜。声明可以依赖更早的声明。语法允许小类型代码、以解码后的小类型为定义域的积、小类型的等同性、代码之间的等同性，以及以外部类型为索引的积。两种等同性消去在签名语言中的反身计算都是命题式的。积的定义域限制保证严格正性。这样可以统一处理相互索引的型族、任意有限阶的边界和无穷分支构造子。无穷分支只需一个外部索引类型，其元素数目没有有限性要求。@kaposi-kovacs-hiits

比较以具有 @eq-cwf 所述严格同构的一对宿主演算为基础。完整的签名编译使用适当的宇宙层级、单位类型、带判断式 $beta$ 与 $eta$ 的 $Pi, Sigma$，以及带判断式反身计算的 $Id,J$。签名中命题式的 $J$ 计算在依赖代数和截面翻译中仍是项。一个可用的宿主扩张是采用 Tarski 分层宇宙，加入下一级的宇宙代码、逐层解码和代码提升。提升与恒等、复合及代码构造相容，提升后解码与原解码判断地相等。相继式侧给代码增加右规则和相应的交换，给单位消去增加末变量上的头规则及其主切。和类型的 $eta$ 在泛型主上下文中写成 $pair(fst(q),snd(q))∼q$，任意实例由截面替换得到。按 @dependent-calculus 的逐规则论证，这些宿主规则也保持严格同构。

递归计算签名的代数 $cal(A)(Xi)$、依赖代数 $cal(D)(Xi,a)$ 和截面 $cal(S)(Xi,a,d)$。空前缀用单位记录，非空前缀逐声明追加依赖字段。有判断式 $Sigma$-$eta$ 时，逐字段投影和重新配对给出记录与望远镜的两种等价写法。若单位类型只有 $beta$，保留开头的单位分量。@kaposi-kovacs-hiits

1. 把 $cal(A)(Xi)$ 的字段逐个声明为构造子 $a^*$，后续字段的类型代入已声明的前缀。型族字段给出代码，解码给出相应类型。
2. 将 $cal(D)(Xi,a^*)$ 的字段取为动机和分支数据 $d$。小等同性的依赖字段让运输后的左端值与右端值比较。继续在这样的等同性上应用同一规则，就得到更高阶的相干字段。
3. 从 $cal(S)(Xi,a^*,d)$ 逐字段给出截面运算，其类型代入此前已声明的截面字段。型族声明的积字段先处理索引，再由宇宙一栏得到对该型族元素的消去函数。点构造和路径构造的截面字段给出命题式计算见证。各阶见证的两端通过此前的见证运输至同一纤维。

若把递归作为原始规则，同样编译代数同态 $cal(M)(Xi,a^*,a)$ 的字段。型族字段给出到目标代数的映射，其余字段给出保持构造子的见证。若递归由归纳规则定义，直接编译这个定义。@kaposi-kovacs-hiits

例如 $p,q:x=y$ 时，令 $L(r)=DPath_(C)(r;d_x,d_y)$。$theta:Id_(Id_(A)(x,y))(p,q)$ 的依赖分支要求 $Id_(L(q))(tr_(L)(theta,d_p),d_q)$ 的一个项。截面运算的计算见证再用此前的点和路径计算对齐这两端。对任意有限阶重复同一编译步骤，保留其中所需的运输。

== 局部规则与统一比较 <hit-signature-metatheorem>

打开截面字段开头的积，把索引、动机和分支记为 $D$。最后的主项类型为 $P_D$，结果族为 $R_D$，位于 $Gamma . P_D$。在项语法用 $e_D(u):R_D[s_(u)]$，在相继式语法用带末尾主假设的 $H_D:R_D$ 以及 $E_D(u)=H_D[s_(u)]$。函数形式以抽象恢复。有延续的左规则再将延续切入 $H_D$。规则各处的类型按绑定表达式编译。变量取相应投影，绑定打开后递归处理其体，构造子和计算见证用右规则，消去表达式用头和截面。类型形成、右规则的交换逐参数提升到各自的绑定望远镜。头规则的交换把 $H_D[rho^(+P_D)]$ 送到 $H_(D[rho])$。见证类型由同一个编译给出。若另外指定有类型的判断式构造子计算 $e_D(c(v)) equiv b_D(v)$，把其右端按同一规则编译为主切的结果。相继式等价由这些局部式生成。

*定理。* 对宿主上任意良构的上述签名，生成的两套语法商严格 CwF 同构。它保持每个构造子、归纳和递归运算及其计算见证，也保持可选的判断式计算。构造对外部参数再索引自然，允许迭代扩张。

*证明。* 沿绑定望远镜逐声明提升替换时，前缀是先前的提升，新增分量是末变量。配对唯一性因此给出提升与复合的相容性。对绑定表达式作递归，变量情形读取分量，普通运算和右规则使用各参数的交换，元组情形先处理前缀，再提升到下一分量。消去使用
$
  E_D(u)[rho] &∼ H_D[s_(u) rho] \
              &∼ H_D[rho^(+P_D)][s_(u[rho])] \
              &∼ E_(D[rho])(u[rho]).
$
这也使见证的两个端点落在同一再索引后的等同性类型中，内部运输继续使用宿主的 $J$。

读出 $F$ 将头送到沿投影弱化参数后作用于末变量的项消去。回写 $G$ 将项消去送到头与截面的复合。二者在构造子、见证和普通运算上逐参数处理。用上述替换式同时归纳判断、等式与替换元组，得到各规则前提及结论的类型保持。后续截面字段用此前字段的归纳结果，转换使用归纳所得的类型等式。$F$ 把新交换式读成项替换，把判断式主切读成规定的计算。$G$ 反向将每条规定的计算送到主切。命题式计算在两个方向都作为见证项翻译，同余给出生成等式的保持。

往返时，元组由分量恢复，普通及右运算由参数归纳恢复。对项消去，用 $pi s_(u)=Idmap$ 及 $q[s_(u)]=u$ 恢复主项。对头，往返得到 $H_(D[pi])[s_(q)]$，经头交换化为 $H_D[pi^(+P_D)][s_(q)]$，其替换依分量等于恒等。延续的往返使用截面展开，函数形式使用 $Pi$-$eta$。因此两翻译在商上严格互逆。相同的绑定编译也直接适用于按此格式给出的、有类型的环境规则，所以下列例子可用环境型及判断式点计算。定理比较生成语法，某个特定模型中是否存在满足这些消去规则的代数是独立的语义问题。$square$

例如外部小类型 $A$ 可以给出任意分支树构造子 $upright("node"):((a:A) arrow T) arrow T$。分支得到参数 $f:(a:A) arrow T$ 和归纳数据 $(a:A) arrow C(f(a))$。若点计算取判断式，主切向分支传入 $lambda a. E_D(f(a))$，无需枚举 $A$ 的元素。

== 依赖绑定规则的比较 <hit-binding-rules>

也可从独立给出的有类型规则入手。把有序规则参数的前缀 $D$ 留在基底 $Gamma$，从首个选定主参数开始，把整个依赖后缀表示成望远镜 $T_(D)$。普通项参数直接成为字段。若参数是局部绑定望远镜 $Theta$ 下的 $b:B$，便把字段设为 $Pi_(Theta) B$，用抽象填字段，用应用恢复原前提。两个变换由 $beta eta$ 互逆，且与再索引交换。后缀中的类型前提可使用原呈现已给出的代码。依赖于任意指定判断等式的参数限制需要另行表示，规则必须能在其泛型元组上通过类型检查。@bauer-haselwarter-lumsdaine

例如，对于 $a:A$、$b:B(a)$ 以及 $z:C(a,b)$ 下的方法 $d(z):L(a,b,z)$，后缀依次由 $x:A$、$y:B(x)$、$f:Pi_(z:C(x,y)) L(x,y,z)$ 组成。原规则的实例给出 $(a,b,lambda z.d(z))$，末字段只需要所选两项上的方法。设 $pi_(D):Gamma . T_(D) arrow Gamma$ 为投影，$q_(D)$ 为泛型元组，$s_(u)=⟨Idmap,u⟩$ 为截面。以 $H_(D):R_(D)$ 位于 $Gamma . T_(D)$ 的头规则替代 $e_(D)(u):R_(D)[s_(u)]$，加入沿整条望远镜的交换 $H_(D)[rho^+]∼H_(D[rho])$。递归把原等式及其条件中的消去编译为头接截面，对绑定参数逐个提升。命题式计算仍是其编译后等同性类型中的项。

*命题。* 两套规则扩张的严格模型范畴在共同宿主的 split CwF 模型范畴上同构。读出头取 $e_(D[pi_(D)])(q_(D))$，从头恢复项取 $H_(D)[s_(u)]$。提升的底分量与末元组分别为 $rho pi_(D[rho])$ 和 $q_(D[rho])$，故项的再索引推出头交换。分量唯一性又给出 $rho^+s_(u[rho])=s_(u)rho$，故头交换推出项的再索引。项的往返用 $pi_(D)s_(u)=Idmap$ 和 $q_(D)[s_(u)]=u$。头的往返用 $pi_(D)^+ s_(q_(D))=Idmap$。这些恒等式在绑定下仍成立，因此对规则表达式归纳即得等式两端和条件的保持。严格映射保持投影、泛型元组和截面，故两变换在模型及其映射上互逆。取各自自由模型即得严格语法同构。此结果适用于具有上述表示的任意已给定的高阶归纳规则。生成新的归纳规则及在特定模型中构造其代数是独立的义务。$square$

== 圆周与判断式点计算

用 $J$ 定义依赖路径 $DPath_(C)(p;a,b)=Id(tr_(C)(p,a),b)$ 和依赖作用 $apd_(h)(p)$，其反身分支为反身项。圆周有闭类型 $S^(1)$、$base:S^(1)$ 及 $loop:Id_(S^(1))(base,base)$。消去数据为 $D=(C,b,l)$，其中 $C$ 在 $Gamma . S^(1)$ 上，$b:C(base)$，$l:DPath_(C)(loop;b,b)$。左规则取 $H_(D):C$，加入 $H_(D)[s_(base)]∼b$。环路计算由新项给出
$ beta_(loop)(D):
  Id_(DPath_(C)(loop;b,b))(apd_(H_(D))(loop),l). $
其左端由点主切转型。项语法取同样的见证类型，以通用消去 $E^(T)_(D[pi])(q)$ 取代 $H_(D)$。这保留了基点的判断性计算和环路的命题性计算。@hott-book

圆周还可检验单价结构。给定小类型的自等价 $e$，由单价纤维中心取宇宙环路 $p$，使 $idtoequiv(p)=e$。沿圆周递归把 $base$ 送到该代码并把 $loop$ 送到 $p$。恒定族运输的路径由 $J$ 构造，用它调整环路分支，再由 $apd$ 计算和左消去得到普通路径作用的见证。于是 $loop=refl_(base)$ 将推出 $e$ 等于恒等等价。在具备非恒等自等价的模型中，这检测到生成环路。

== 图、参数化推出与球面

对外部有限有向图，加入每顶点的点 $v_(i)$ 与每条边的路径 $e_(j):Id(v_(s(j)),v_(t(j)))$。分支为每顶点的 $d_(i):C(v_(i))$ 和每条边的依赖路径数据 $l_(j):DPath_(C)(e_(j);d_(s(j)),d_(t(j)))$。加入各点的主切和 $Id(apd_(H_(D))(e_(j)),l_(j))$ 的见证，其类型由端点主切对齐。单顶点单自环即圆周。这个方案也适用于有重边、孤立点或空顶点集的有限图。

对环境中的张成 $A arrow.l S arrow B$，取 $f:S arrow A,g:S arrow B$，其中所有数据可依赖基底 $Gamma$。推出类型 $P$ 有两侧点 $inl(a),inr(b)$ 及 $glue(c):Id_(P)(inl(f c),inr(g c))$。给定 $C$ 于 $Gamma . P$，两侧分支 $d_(A),d_(B)$ 分别位于 $Gamma . A,Gamma . B$，第三分支 $d_(S)$ 位于 $Gamma . S$，其类型是
$ DPath_(C)(glue(c);d_(A)(f c),d_(B)(g c)). $
相继式的两个点主切分别给出 $d_(A)[s_(a)],d_(B)[s_(b)]$。在 $Gamma . S$，加入 $Id(apd_(H_(D))(glue(q)),d_(S))$ 的见证。末变量 $q$ 所定义的两个端点替换，经点主切对齐到上述两侧分支。替换进入张成时，$f,g$ 与胶合分支沿 $S$ 提升，两侧分支沿 $A,B$ 提升，动机沿 $P$ 提升。配对方程给出端点替换的交换，$J$ 的再索引给出依赖路径类型的交换，故适用扩张同构。@hott-book

对任意有限正维球面，从 $Omega_(0)=A,r_(0)=a$ 及族 $K_(0)=C,b_(0)=b:C(a)$ 出发，定义有基点环路和其依赖分支
#sphereTower
当 $k=0$ 时，$K_(1)(p)$ 是沿环路 $p$ 把 $b$ 连到自身的依赖路径类型。下一层的基点是 $refl_(a)$，分支基点是 $refl_(b)$。此时被运输的已是一条路径，所以第二层的类型比较的是两条路径。

反身运输对齐 $b_(k+1)$ 的类型。若 $h_(0):C$ 且 $h_(0)(a)≡b$，令 $h_(k+1)(p)=apd_(h_(k))(p)$，按反身计算归纳得 $h_(k)(r_(k))≡b_(k)$。所有式子由 $J$ 与再索引构成，故保持替换。对固定外部整数 $n>0$，取 $A=S^(n)$，加入基点 $a$ 与生成项 $omega_(n):Omega_(n)$。分支 $l:K_(n)(omega_(n))$ 配一个点主切及见证 $Id_(K_(n)(omega_(n)))(h_(n)(omega_(n)),l)$。这给出适用扩张同构的每个有限正维球面。@hott-book

这些扩张保持空上下文、依赖结构和路径归纳，故 @homotopy-localization 的弱等价与相对路径构造在扩张语法中仍成立。严格逆传送弱等价和边界再索引，因此保持扩张后的 Rezk 局部化及迭代的派生截面空间。

== 嵌套多项式参数 <hit-polynomial-arguments>

对给定表达的外部多项式，复合可编译为一个参数望远镜。取外部形状 $S,T$ 与位置族 $E,B$。
#nestedPolynomialFormula

对于 $(s,h):P(Q(X))$，置 $g(e)=fst(h(e))$、$f(e,b)=snd(h(e))(b)$，得到 $((s,g),f)$。逆向把它送回 $(s,lambda e. pair(g(e),lambda b. f(e,b)))$。两个往返由 $Pi, Sigma$ 的 $beta eta$ 判断地等于恒等，且与再索引交换。有限层嵌套由复合归纳得到。

将构造子参数改用 $w:S'$ 和 $f:E'(w) arrow X$ 后，归纳分支对动机 $C$ 所需的全部递归假设是 $Pi_(b:E'(w)) C(f(b))$。两个互逆映射将原来的嵌套参数和该分支重新打包。可在展开后表达的高阶边界也用同一变换并保留见证。于是 @hit-signature-metatheorem 适用于这类嵌套呈现。若外部算子是黑箱，则需另行分析其严格正性及动机的依赖提升。@kaposi-kovacs-hiits

=== 带索引的复合及其依赖动机 <hit-indexed-polynomials>

对于外部索引类型 $I,J,K$，取形状 $S(i),T(j)$，位置 $E(i,s),B(j,t)$，以及索引映射 $n(i,s,e):J$、$m(j,t,b):K$。令 $P(Y)(i)=Sigma_(s:S(i)) Pi_(e:E(i,s)) Y(n(i,s,e))$，$Q(X)(j)=Sigma_(t:T(j)) Pi_(b:B(j,t)) X(m(j,t,b))$。复合的形状、位置及其索引为
$ W(i) &= Sigma_(s:S(i)) Pi_(e:E(i,s)) T(n(i,s,e)), \
  D(i,(s,g)) &= Sigma_(e:E(i,s)) B(n(i,s,e),g(e)), \
  r(i,(s,g),(e,b)) &= m(n(i,s,e),g(e),b). $
于是 $P(Q(X))(i)$ 与 $Sigma_(w:W(i)) Pi_(d:D(i,w)) X(r(i,w,d))$ 严格同构。正向取 $g(e)=fst(h(e))$、$f(e,b)=snd(h(e))(b)$。逆向取 $h(e)=pair(g(e),lambda b.f(e,b))$。两向都使用同一个目标索引 $r$，两个往返由 $Pi, Sigma$ 的 $beta eta$ 给出，并与再索引交换。

若动机是 $C(k,x)$，其中 $x:X(k)$，则展开后的递归假设为 $Pi_(d:D(i,w)) C(r(i,w,d),f(d))$，等价于先按 $e$ 再按 $b$ 给出假设。沿位置对的柯里化与由两个投影给出的逆变换通过 $Sigma$-$eta$ 对齐索引，再由 $Pi$-$eta$ 恢复原函数。取 $I=K$ 可用于返回 $X(i)$ 的递归构造子。对任意有限层嵌套迭代此计算，展开后仍良型的边界与计算规则可据 @hit-binding-rules 一并翻译。

#include "higher-inductive-semantics.typ"
#include "higher-inductive-infinity-models.typ"
#include "higher-inductive-extraction.typ"
#include "higher-inductive-boundary-normalization.typ"
#include "higher-inductive-presheaf.typ"
#include "higher-inductive-towers.typ"
#include "higher-inductive-conditional-initiality.typ"
#include "higher-inductive-conditional-conservativity.typ"
#include "higher-inductive-filler-refinements.typ"
#include "higher-inductive-base-change.typ"
#include "higher-inductive-unique-lifts.typ"
#include "higher-inductive-homotopy-change.typ"
#include "higher-inductive-cell-sections.typ"
#include "higher-inductive-recursive-lifts.typ"
#include "higher-inductive-recursive-obstruction.typ"
#include "higher-inductive-comparison-path.typ"
#include "higher-inductive-structure-fibration.typ"
#include "higher-inductive-carrier-transport.typ"
#include "higher-inductive-product-transport.typ"
#include "higher-inductive-parametric-section.typ"
#include "higher-inductive-reindexing-obstruction.typ"
#include "higher-inductive-boundary-deformation.typ"
#include "higher-inductive-cap-transport.typ"
#include "higher-inductive-transport-components.typ"
#include "higher-inductive-transport-groupoid.typ"
#include "higher-inductive-transport-winding.typ"
#include "higher-inductive-lift-profiles.typ"
#include "higher-inductive-tower-reindexing.typ"
#include "higher-inductive-effective-descent.typ"
#include "higher-inductive-iterated-descent.typ"
#include "higher-inductive-descent-base-change.typ"
#include "higher-inductive-local-descent.typ"
#include "higher-inductive-derived-sections.typ"
#include "higher-inductive-algebra-pullbacks.typ"
#include "higher-inductive-section-roofs.typ"
#include "higher-inductive-section-roof-example.typ"
#include "higher-inductive-forget-composition.typ"
#include "higher-inductive-coherent-cell-models.typ"
#include "higher-inductive-unary-models.typ"
#include "higher-inductive-finitary-operations.typ"
#include "higher-inductive-coherent-operations.typ"
#include "higher-inductive-tree-monad.typ"
#include "higher-inductive-recursive-test-models.typ"
#include "higher-inductive-coherent-boundaries.typ"
#include "higher-inductive-test-towers.typ"
#include "higher-inductive-composition-models.typ"
#include "higher-inductive-indexed-coherence.typ"
#include "higher-inductive-dependent-coherence.typ"
#include "higher-inductive-dependent-limits.typ"
#include "higher-inductive-infinitary-inputs.typ"
#include "higher-inductive-inverse-sort-diagrams.typ"
#include "higher-inductive-display-fibrations.typ"
#include "higher-inductive-fibrational-tests.typ"
#include "higher-inductive-path-elimination.typ"
#include "higher-inductive-code-elimination.typ"
#include "higher-inductive-code-rectification.typ"
#include "higher-inductive-code-synchronization.typ"
#include "higher-inductive-code-choice-closure.typ"
#include "higher-inductive-shared-code-elaboration.typ"
#include "higher-inductive-shared-code-comparison.typ"
#include "higher-inductive-code-dependency-orders.typ"
#include "higher-inductive-code-definitional-extensions.typ"
#include "higher-inductive-constructor-transport.typ"
#include "higher-inductive-constructor-composition.typ"
#include "higher-inductive-constructor-associativity.typ"
#include "higher-inductive-displayed-rectification.typ"

#include "higher-inductive-displayed-telescopes.typ"
#include "higher-inductive-transfinite-displayed-rectification.typ"
#include "higher-inductive-output-law-rectification.typ"
#include "higher-inductive-overlapping-laws.typ"
#include "higher-inductive-dependent-output-laws.typ"
#include "higher-inductive-diagrammatic-laws.typ"
#include "higher-inductive-cylinder-resolution.typ"
#include "higher-inductive-strict-law-formation.typ"
#include "higher-inductive-split-parameter-formation.typ"
#include "higher-inductive-local-system-formation.typ"
#include "higher-inductive-labelled-tree-formation.typ"
#include "higher-inductive-equivariant-tree-laws.typ"
#include "higher-inductive-quotient-labels.typ"
#include "higher-inductive-erasable-actions.typ"
#include "higher-inductive-recursive-actions.typ"
#include "higher-inductive-mixed-signature-compiler.typ"
#include "higher-inductive-cavallo-harper-fragment.typ"
#include "higher-inductive-indexed-equivalence-compiler.typ"
#include "higher-inductive-iterated-identity-compiler.typ"
#include "higher-inductive-presented-code-compiler.typ"
#include "higher-inductive-graded-arities.typ"
#include "higher-inductive-hierarchical-arities.typ"
#include "higher-inductive-hierarchical-substitution.typ"
#include "higher-inductive-varying-slots.typ"
#include "higher-inductive-root-boundary-extension.typ"
#include "higher-inductive-prescribed-boxes.typ"
#include "higher-inductive-overlapping-tree-boxes.typ"
#include "higher-inductive-moving-label-boxes.typ"
#include "higher-inductive-chart-entering-boxes.typ"
#include "higher-inductive-chart-transition-squares.typ"
#include "higher-inductive-chart-transition-towers.typ"
#include "higher-inductive-supported-transition-substitution.typ"
#include "higher-inductive-product-transition-quotients.typ"
#include "higher-inductive-selected-transition-retractions.typ"
#include "higher-inductive-dependent-selected-profiles.typ"
#include "higher-inductive-pinned-parameter-cubes.typ"
#include "higher-inductive-pinned-dependent-comparison.typ"
#include "higher-inductive-moving-method-domains.typ"

#include "higher-inductive-relative-structure-transport.typ"

#include "higher-inductive-marked-arity-generation.typ"

#include "higher-inductive-fibrant-mark-replacement.typ"

#include "higher-inductive-dependent-mark-replacement.typ"

#include "higher-inductive-arity-syntax-support.typ"

#include "higher-inductive-normalized-method-blocks.typ"

#include "higher-inductive-branching-method-blocks.typ"

#include "higher-inductive-method-cover-saturation.typ"

#include "higher-inductive-relative-saturation-boundaries.typ"

#include "higher-inductive-chart-latching-lifts.typ"
#include "higher-inductive-relative-comparison-corners.typ"
#include "higher-inductive-diagrammatic-comparison-lifts.typ"
#include "higher-inductive-cellular-diagram-latching.typ"
#include "higher-inductive-prefix-cellular-initiality.typ"
#include "higher-inductive-witnessed-cellular-initiality.typ"
#include "higher-inductive-cyclic-conditional-formation.typ"
#include "higher-inductive-cyclic-displayed-induction.typ"
#include "higher-inductive-cyclic-cellular-candidates.typ"
#include "higher-inductive-value-sensitive-candidates.typ"
#include "higher-inductive-guarded-cellular-candidates.typ"
#include "higher-inductive-polynomial-approximation.typ"
#include "higher-inductive-guarded-corner-descent.typ"
#include "higher-inductive-guarded-corner-grammar.typ"
#include "higher-inductive-guarded-boundary-compiler.typ"
#include "higher-inductive-guarded-definitional-extension.typ"
#include "higher-inductive-mutual-face-initiality.typ"
#include "higher-inductive-growing-face-initiality.typ"
#include "higher-inductive-late-face-congruence.typ"
#include "higher-inductive-forced-domain-congruence.typ"
#include "higher-inductive-dependent-demand-indices.typ"
#include "higher-inductive-simultaneous-index-attachment.typ"
#include "higher-inductive-principal-matching-attachments.typ"
#include "higher-inductive-seed-retractions.typ"
#include "higher-inductive-relative-code-beta.typ"
#include "higher-inductive-large-j-choice-obstruction.typ"
#include "higher-inductive-motive-matching-obstruction.typ"
#include "higher-inductive-coded-nesting.typ"
#include "higher-inductive-parameter-adjoints.typ"
#include "higher-inductive-test-base-change.typ"
#include "higher-inductive-unary-coherence-obstruction.typ"
#include "higher-inductive-derived-descent.typ"
#include "higher-inductive-cech-descent.typ"
#include "higher-inductive-algebra-cech-obstruction.typ"
#include "higher-inductive-local-equivalences.typ"
#include "higher-inductive-completed-sections.typ"
#include "higher-inductive-completed-limits.typ"
#include "higher-inductive-local-deformation.typ"
#include "higher-inductive-coherent-deformation.typ"
#include "higher-inductive-nested-deformation.typ"
