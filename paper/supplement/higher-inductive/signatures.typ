#let Id = math.op("Id")
#let El = math.op("El")
#let refl = math.op("refl")
#let tr = math.op("tr")
#let ap = math.op("ap")
#let apd = math.op("apd")
#let DP = math.op("DPath")
#let ind = math.op("ind")
#let rec = math.op("rec")
#let Ty = math.op("Ty")
#let base = math.op("base")
#let loop = math.op("loop")
#let id = math.op("id")
#let idtoeq = math.op("idtoequiv")
#let idEq = math.op("idEquiv")
#let Equiv = math.op("Equiv")

= 高阶归纳类型的相继式扩展 <hit-signatures>

圆周、有限图、参数化同伦推出及有限正维球面的类型均在环境类型层形成。消去动机可取任意环境类型族。宇宙代码与公理式单价按 @tarski-univalence 给定。

== 圆周的消去与主切 <hit-circle>

对 $A in Ty(Gamma)$、$C in Ty(Gamma . A)$ 及 $r:Id_(A)(x,y)$，用 $J$ 定义运输，并记
$ DP_(C)(r; a,b) = Id_(C[s_(y)])(tr_(C)(r,a), b). $ <dependent-path>
给定 $h:C$ 于 $Gamma . A$，$apd_(h)(r)$ 是 $DP_(C)(r;h[s_(x)],h[s_(y)])$ 的项。它由 $J$ 定义，对角分支取 $refl_(h[s_(x)])$。相继式语法中同样用已导出的 $J$ 定义这两项运算。

在依赖 $lambda$ 一侧，加入闭类型 $S^(1)$、点 $base:S^(1)$ 和路径 $loop:Id_(S^(1))(base,base)$。在上下文 $Gamma$，消去数据 $D$ 由
$ C in Ty(Gamma . S^(1)), quad b:C[s_(base)], quad
  l:DP_(C)(loop;b,b) $
组成。给定 $u:S^(1)$，有 $ind_(D)(u):C[s_(u)]$。记 $h^(T)_(D)=ind_(D[pi])(q)$ 为 $Gamma . S^(1)$ 中的通用消去项，$pi$ 为基底投影，$q$ 为末变量。规定点计算和环路计算
$ ind_(D)(base) &≡ b, \
  beta^(T)_("loop")(D) &: Id_(K_(D))(apd_(h^(T)_(D))(loop),l), \
  K_(D) &= DP_(C)(loop;b,b). $ <circle-computation>
第二行是项构造规则。其类型的左端由第一行把 $h^(T)_(D)[s_(base)]$ 转换为 $b$。这是 HoTT Book §6.4 与附录 A.3.2 的计算方式。@hott-book

在相继式一侧，分别给出 $S^(1)$、$base$ 和 $loop$ 的形成或右规则，三者在任意上下文中由闭对象弱化得到。用本侧的 @dependent-path 表达数据 $D$，加入主假设左规则及主切
$ Gamma . S^(1) tack.r H_(D):C,
   quad
   H_(D)[s_(base)] ∼ b. $ <circle-cut>
主假设为末变量 $q:S^(1)[pi]$，$C$ 可以依赖 $q$。若同样加入延续式左规则，则由 @dep-continuation-expansion 的形式展开为一次切，即 $L_(D)(k) ∼ k[s_(H_(D))]$。一般消去是 $E_(D)(u)=H_(D)[s_(u)]$。环路计算另由项构造给出
$ beta^(S)_("loop")(D): Id_(K_(D))(apd_(H_(D))(loop),l). $ <circle-loop-witness>
主切 @circle-cut 使其左端具有 $K_(D)$ 型。两侧的环路计算都以项见证；生成判断等式的主切是 @circle-cut 的点计算。对相继式左规则加入基本结构步的提升交换 $H_(D)[rho^(+S^(1))] ∼ H_(D[rho])$。对环路计算项加入 $beta^(S)_("loop")(D)[rho] ∼ beta^(S)_("loop")(D[rho])$。其中 $C$ 沿提升再索引，$b,l$ 沿基底再索引。闭形成和右规则的稳定性来自终态射及结构复合律。

== 单主证明消去规则的扩展定理 <hit-transfer>

将圆周中的主公式和数据放入以下一般形式。给定依赖于基底 $Gamma$ 的数据 $D$，主公式为 $P_(D) in Ty(Gamma)$，消去的结果族为 $R_(D) in Ty(Gamma . P_(D))$。依赖 $lambda$ 侧的消去为 $E^(T)_(D)(u):R_(D)[s_(u)]$。类型形成、点构造和路径构造都有已指定的类型和参数望远镜。判断性点计算以新点构造子为主证明，右侧由分支和结构再索引给出。路径计算若以项给出，其类型在形成、右规则、消去及点计算之后形成。这样的规则族中，每个绑定参数都沿所在望远镜提升替换。依赖 $lambda$ 侧的替换按元语法进入全部参数。

相继式侧独立加入对应的形成与右规则、主假设左规则 $H_(D):R_(D)$ 于 $Gamma . P_(D)$，以及通过显式切定义的 $E_(D)(u)=H_(D)[s_(u)]$。给出形成、右规则和路径计算项与基本结构步的交换。左规则使用
$ H_(D)[rho^(+P_(D))] ∼ H_(D[rho]). $ <hit-head-exchange>
每条判断性点计算给出一个主切，左侧是把该点构造切入 $H_(D)$。路径计算若以项见证，则独立加入本侧相应类型的项构造子。若见证 $B_(D)$ 位于 $Gamma . Theta_(D)$，它的交换式是 $B_(D)[rho^(+Theta_(D))] ∼ B_(D[rho])$，其中后缀沿 $rho$ 逐声明再索引。这里要求各主切和交换式能用先前已给出的形成、结构和点计算对齐类型，路径见证的类型也按前述次序检查。这些是对待扩展规则族的类型条件。

*定理。* 对上述扩展，两个带结构语法商仍严格同构。扩展后的翻译严格保持每个指定形成、点与路径构造、导出消去及路径计算见证。同一相继式上的局部判断等式与其译像的判断等式等价。

*证明。* 基本结构步生成任意结构推导，因此 @hit-head-exchange 先推广到任意 $rho$。用配对的复合律得
$ s_(u) ∘ rho ∼ rho^(+P_(D)) ∘ s_(u[rho]),
  quad E_(D)(u)[rho] ∼ E_(D[rho])(u[rho]). $ <hit-cut-stability>
新形成、右规则及见证的交换也按同一复合归纳推广。由此可以把 @dependent-insertion 的代换引理扩展到新表达式，消去情形用 @hit-cut-stability，见证情形用其交换式。

令 $F(H_(D))=E^(T)_(F(D)[pi])(q)$，令 $G(E^(T)_(D)(u))=H_(G(D))[s_(G(u))]$。向通用项代入截面 $s_(F(u))$ 时，$pi ∘ s_(F(u))=id$ 且 $q[s_(F(u))]=F(u)$，故 $F(E_(D)(u))$ 是以 $F(u)$ 为主证明的消去。主切因此译为依赖 $lambda$ 侧的点计算。反向翻译借助主切和代换引理保持这些点等式。相继式的交换在 $F$ 下由元语法替换进入实参与绑定处的定义得到。对于见证，两个翻译分别保留该见证构造子及数据。其类型用上述消去对应和旧的 $J$ 对齐，对 $G$ 则用下面的通用左规则等式对齐。

在相继式侧，通用项的往返给出
$ H_(D[pi])[s_(q)] ∼ H_(D)[pi^(+P_(D))][s_(q)] ∼ H_(D), $ <hit-roundtrip>
最后一步用 $pi^(+P_(D)) ∘ s_(q) ∼ id$。若有延续式规则，先展开为一次切再用同一个等式。另一侧消去的往返由代入通用项的计算给出。对形成、右规则和见证，往返分别由构造子的同余和参数的归纳假设给出。于是 @dependent-reading、@dependent-insertion、@dependent-inverses 的归纳在全部新增规则上闭合，得到严格逆。有类型同余的反映由往返得到。$square$

对圆周，$P_(D)=S^(1)$，$R_(D)=C$。先加形成、右规则、左规则与点计算，便可形成 @circle-loop-witness，所需交换由 @hit-cut-stability 和先前的 $J$ 交换逐参数对齐。于是定理适用。特别地，$F$ 将 @circle-loop-witness 送到 @circle-computation 的指定二阶项，并以 $G$ 恢复该项。该论证也适用于另行指定闭圆周代码的版本，只需在两边加同形的闭代码与解码等式 $El(hat(S)^(1)) ≡ S^(1)$，后者在相继式侧按局部宇宙解码处理。

== 圆周环路与宇宙等价的检测 <circle-detection>

圆周扩展给出一个只用现有单价公理的检测。先取任一环境类型 $A$、$a:A$ 与 $p:Id_(A)(a,a)$。对恒定族，用 $J$ 构造路径 $c(r,a):tr_(A)(r,a)=a$。规定路径复合 $r ⋅ s$ 先走 $r$ 后走 $s$，可用 $J$ 选取左单位判断计算。令
$ h = rec_(A)(a,p) := ind_(D),
  quad D=(A,a,c(loop,a) ⋅ p), $
其中首个 $A$ 表示恒定动机，$h(u)=ind_(D)(u)$。有 $h(base) ≡ a$。用 $J$ 从反身情形导出 $apd_(h)(r)=c(r,h(x)) ⋅ ap_(h)(r)$。因此 @circle-computation 给出
$ c(loop,a) ⋅ ap_(h)(loop) = c(loop,a) ⋅ p $
的路径。沿左因子作 $J$ 可消去公共左因子，得到 $ap_(h)(loop)=p$ 的见证。这是圆周递归的环路计算。@hott-book

在 $u:cal(U)$、$e:Equiv(El(u),El(u))$ 的上下文，单价公理给出 $idtoeq_(u,u)$ 在 $e$ 处的纤维中心 $(p,epsilon)$，其中 $p:Id_(cal(U))(u,u)$，$epsilon:idtoeq_(u,u)(p)=e$。令 $h=rec_(cal(U))(u,p)$。若给定 $nu:Id_(Id_(S^(1))(base,base))(loop,refl_(base))$，则施加 $r ↦ ap_(h)(r)$，再用递归计算，得到 $p=refl_(u)$。施加 $idtoeq_(u,u)$ 并用 $epsilon$ 对齐起点，即得
$ Id_(Id_(S^(1))(base,base))(loop,refl_(base))
  arrow Id_(Equiv(El(u),El(u)))(e,idEq_(El(u))). $ <loop-detection>
这是以宇宙自等价检测生成环路的条件命题。它在扩展的两侧由同一个带结构同构传送。在满足这些扩张规则且拥有非恒等小类型自等价的模型中，该式推出生成环路与反身路径不同伦。

== 有限有向图的高阶归纳类型 <hit-graphs>

固定外部有限有向图 $(V,J,s,t)$，其中 $s,t:J arrow V$。加入闭类型 $X_(G)$，对 $i in V$ 加点 $v_(i):X_(G)$，对 $j in J$ 加路径
$ e_(j):Id_(X_(G))(v_(s(j)),v_(t(j))). $
取 $C in Ty(Gamma . X_(G))$。消去数据包含每个顶点的 $d_(i):C[s_(v_(i))]$ 及每条边的
$ l_(j):DP_(C)(e_(j);d_(s(j)),d_(t(j))). $
依赖 $lambda$ 侧要求点计算 $E^(T)_(D)(v_(i)) ≡ d_(i)$，每条边的计算为 $apd_(h^(T)_(D))(e_(j))=l_(j)$ 的见证。相继式侧设 $H_(D):C$ 于 $Gamma . X_(G)$，局部主切 $H_(D)[s_(v_(i))]∼d_(i)$，每条边的计算项类型为
$ Id_(DP_(C)(e_(j);d_(s(j)),d_(t(j))))(apd_(H_(D))(e_(j)),l_(j)). $
两端的类型由相应顶点的主切对齐。交换式对一个左规则节点及其各分支逐项应用，见证按基底交换。因而 @hit-transfer 给出图类型语法的严格同构。单顶点单自环恢复 @hit-circle，两个顶点和一条边给出区间，单顶点多个自环给出有限个圆周的楔形图的语法。

#include "pushouts.typ"

== 有限正维球面的依赖路径塔 <hit-spheres>

固定基底 $Gamma$、类型 $A in Ty(Gamma)$、点 $a:A$，以及 $C in Ty(Gamma . A)$ 和 $b:C[s_(a)]$。先给出任意有限阶的有基点环路塔及依赖提升。定义 $Omega_(0)=A,r_(0)=a$。递归设
$ Omega_(k+1) &= Id_(Omega_(k))(r_(k),r_(k)), \
  r_(k+1) &= refl_(r_(k)). $
令 $K_(0)=C$，$b_(0)=b$。给定族 $K_(k)$ 于 $Omega_(k)$、基点项 $b_(k):K_(k)(r_(k))$，定义下一族及其基点
$ K_(k+1)(p) &= Id_(K_(k)(r_(k)))(tr_(K_(k))(p,b_(k)),b_(k)), \
  b_(k+1) &= refl_(b_(k)) : K_(k+1)(r_(k+1)). $ <sphere-dependent-tower>
第二行的类型由反身运输计算对齐。这里每个 $k$ 都是外部自然数，并在当前上下文中展开为有限的等同性构造。

若 $h:C$ 于 $Gamma . A$ 且 $h[s_(a)] ≡ b$，令 $h_(0)=h$，并递归设 $h_(k+1)(p)=apd_(h_(k))(p)$。该项属于 $K_(k+1)(p)$，因为两端的 $h_(k)(r_(k))$ 判断等于 $b_(k)$。由 $apd$ 的反身计算，$h_(k+1)(r_(k+1)) ≡ b_(k+1)$，完成同时归纳。所有类型和动作都由 $Id$ 形成、$J$、反身项、扩张及再索引构成，故严格随参数替换。这给出 HoTT Book §6.4 所述依赖高阶环路的一个递归写法。@hott-book

固定正整数 $n$，加入闭类型 $S^(n)$、基点 $base_(n)$ 及生成项 $omega_(n):Omega_(n)(S^(n),base_(n))$。用 $A=S^(n),a=base_(n)$ 实例化上面的塔。消去数据为 $D=(C,b,l)$，其中 $l:K_(n)(omega_(n))$。在依赖 $lambda$ 侧给出消去 $ind_(D)$、判断性点计算 $ind_(D)(base_(n)) ≡ b$，以及见证
$ beta_(n)^(T)(D) : Id_(K_(n)(omega_(n)))(h_(n)^(T)(omega_(n)),l), $ <sphere-computation>
其中 $h_(n)^(T)$ 由通用截面 $ind_(D[pi])(q)$ 按上述归纳构造。相继式侧的主公式为 $S^(n)$，设 $H_(D):C$ 于 $Gamma . S^(n)$，以 $H_(D)[s_(base_(n))]∼ b$ 为局部主切。用 $H_(D)$ 构造相应作用 $h_(n)^(S)$，并以它代入 @sphere-computation 给出 $beta_(n)^(S)$ 的类型。两侧先给出点规则再检查见证，因点计算正是递归开始所需的 $h_(0)(base_(n))≡ b$。见证的交换由 @sphere-dependent-tower 的再索引归纳和通用左规则的提升交换对型。因此 @hit-transfer 逐个 $n$ 适用。$n=1$ 恢复圆周签名，$n=2$ 的生成项为反身环路上的二阶路径，计算由三阶项见证。

== 扩张后的无穷范畴与路径空间 <hit-localization>

*推论。* 圆周、有限有向图、参数化同伦推出与有限正维球面的上述语法扩张均诱导对应上下文局部化的无穷范畴等价。@identity-space 和 @all-degrees 的派生截面公式对扩张后的两侧同样成立，并与这一等价相容。

基底依赖结构、终对象和路径归纳规则仍是 @dependent-syntax 的指定结构，所以 @display-pullbacks 的纤维范畴证明适用于含新增类型和项的整个上下文范畴。弱等价仍由望远镜路径和双侧同伦逆定义。由 @hit-transfer 的严格同构保持这些构造，扩张后重新定义的两个弱等价类互相对应。对 Rezk 分类图逐分量应用同构，就得到 @rezk-localization 的比较。相对路径对象和沿依赖投影的重索引也由同一同构保持，故 @iterate-identity 中的每一次边界实例化都可随之传递。

例如，取源上下文为空、目标为圆周，$loop$ 经 @identity-space 给出从基点替换到自身的映射空间路径。相继式的主切恢复基点，而 @circle-loop-witness 通过下一层相对路径空间表示环路计算见证。这说明新路径构造及其命题性计算都进入比较。
