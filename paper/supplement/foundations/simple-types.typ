#let gbId = math.op("id")
#let gbApp = math.op("app")
#let gbC = math.op("Ctx")
#let gbHead = math.op("head")
#let gbMT = math.op("MT")

= 简单类型基例与原 GMZ 同构 <simple-types>

== 蕴涵片段的有限规则表 <implicational-presentation>

给定原子类型集，简单类型由原子与 $A arrow B$ 生成，上下文是有限的带类型变量表。每个类型在再索引下取自身。箭头类型取 @dependent-logic 中依赖积规则的常值族实例。两侧判断都在这个蕴涵片段中生成。依赖 $lambda$ 一侧由变量、抽象及应用生成，等式由类型内的 $alpha,beta,eta$ 与同余生成。替换是逐变量给出同类型项的元组，作用用避免捕获的同时替换计算。相继式一侧独立采用以下规则表。

- 结构推导由恒等、到空表的唯一映射、复合、投影 $pi_(A):Gamma . A arrow Gamma$、单变量截面 $s_(u):Gamma arrow Gamma . A$ 及提升 $rho^(+A):Delta . A arrow Gamma . A$ 生成。初始证明为末变量 $q_(A)$。形如 $t[rho]$ 的节点为显式再索引，特别地 $t[s_(u)]$ 为单变量切。
- 结构等式为范畴的单位与结合律、空表映射唯一性、$t[gbId]∼t$ 和 $t[tau][rho]∼t[tau compose rho]$。每个扩张带投影、末变量和重构等式
  $
    pi_(A) compose s_(u) &∼ gbId, & q_(A)[s_(u)] &∼ u, \
    pi_(A) compose rho^(+A) &∼ rho compose pi_(A), & q_(A)[rho^(+A)] &∼ q_(A), \
    tau &∼ (pi_(A) compose tau)^(+A) compose s_(q_(A)[tau])
                            && (tau:Delta arrow Gamma . A).
  $
  两侧投影及末变量由映射的定义域和余域确定。配对 $⟨rho,u⟩=rho^(+A) compose s_(u)$ 因而由两分量唯一确定。变量重命名可逐分量配出。弱化、交换和收缩分别取忘却、重排和重复相应分量的结构推导。
- 蕴涵右规则把 $Gamma . A tack.r t:B$ 送到 $Gamma tack.r lambda t:A arrow B$。左规则在 $Gamma$ 给定 $a:A$ 时形成 $Gamma . (A arrow B) tack.r H_(a):B$。主假设是末尾的函数变量。任意函数证明 $f:A arrow B$ 的消去写成 $E(f,a)=H_(a)[s_(f)]$。若左规则还有后续证明 $k:C$ 于 $(Gamma . (A arrow B)).B$，则它的局部展开为 $k[s_(H_(a))]$。
- 右规则交换为 $(lambda t)[rho]∼lambda(t[rho^(+A)])$，左规则交换为 $H_(a)[rho^(+(A arrow B))]∼H_(a[rho])$。两式可只在投影和截面及其逐次提升上生成。结构重构按目标长度把任一推导分解为这些映射的复合，故交换式推广到任意 $rho$。主切及展开为
  $
    H_(a)[s_(lambda t)] &∼ t[s_(a)], \
    lambda E(f[pi_(A)],q_(A)) &∼ f.
  $

*命题。* 取上述相继式局部等式生成的有类型同余后，所得简单类型语法与依赖 $lambda$ 一侧的简单类型语法严格同构，保持上下文、替换、类型、项和箭头类型结构。

*证明。* 记 $F_(gbHead)$ 为取项解释的翻译。它把结构推导读成同时替换的元组，把显式切执行为替换。$H_(a)$ 译为 $gbApp(q,a[pi])$，其中 $q$ 和 $pi$ 属于函数主假设扩张。因此 $F_(gbHead)(E(f,a))≡gbApp(F_(gbHead)(f),F_(gbHead)(a))$，主切与展开分别译为 $beta$、$eta$。结构方程译为元组方程，逻辑交换译为同时替换进入绑定的计算。

反向翻译 $G_(gbHead)$ 用投影弱化末变量得到任意位置的变量，用结构配对解释替换元组，用 $E$ 解释应用。两条截面复合 $s_(f) compose rho$ 与 $rho^(+(A arrow B)) compose s_(f[rho])$ 的投影和末分量相同，故左规则交换给出 $E(f,a)[rho]∼E(f[rho],a[rho])$。抽象的情形用其提升交换，变量用配对的分量计算。因此对项作语法归纳可知 $G_(gbHead)$ 保持同时替换，并把 $beta,eta$ 译为上述主切与展开。$F_(gbHead)G_(gbHead)$ 的应用情形由 $F_(gbHead)(E(f,a))$ 的计算得到，其余为同名构造。对独立左规则头，另一往返计算为
$
 G_(gbHead) F_(gbHead)(H_(a)) ∼ H_(a[pi])[s_(q)]
   ∼ H_(a)[pi^(+(A arrow B))][s_(q)] ∼ H_(a).
$
最后一步用 $pi^(+(A arrow B)) compose s_(q)∼⟨pi,q⟩∼gbId$。独立延续先用局部展开恢复。对任意显式再索引使用已证的替换保持，对结构推导比较重构分量，故两复合在商上均为恒等。特别地，两个证明的局部等价由其 $beta eta$ 像精确刻画。$square$

== 固定参数的切片及其复合 <gmz-slice>

固定参数表 $Gamma$。在两侧的上下文范畴 $gbC$ 中取切片 $gbC slash Gamma$ 的满子范畴 $cal(D)_(Gamma)$，对象是 $gbId_(Gamma)$ 和所有 $pi_(A):Gamma . A arrow Gamma$。用 $bold(1)$ 表示前者，用 $A$ 表示后者。$bold(1)$ 是范畴的形式终对象。若 $Delta$ 为 $Gamma$ 或 $Gamma . A$，记其基底箭头为 $p_(Delta)$。到 $B$ 的箭头等价于在 $Delta$ 上给出 $B$ 型项。两方向为
$
  rho mapsto q_(B)[rho],
  quad u mapsto ⟨p_(Delta),u⟩.
$
所有等号取在相应语法商上，互逆性由配对方程得出。到 $bold(1)$ 的箭头唯一，由 $p_(Delta)$ 给出。设 $rho:Delta arrow Gamma . B$ 的末分量为 $u$，$tau:Gamma . B arrow Gamma . C$ 的末分量为 $v$，则 $tau compose rho$ 的末分量为 $v[rho]$。这就是在合成时保持 $Gamma$ 的全部参数并代入新变量。恒等的末分量是 $q$。于是 $F_(gbHead)$ 及其逆限制为两侧这种满子范畴之间的同构，记为 $F_(Gamma)^(gbHead)$。

在依赖 $lambda$ 一侧，$A arrow B$ 的末分量写成 $Gamma,x:A tack.r t:B$，柯里化将它写为 $Gamma tack.r lambda x . t:A arrow B$；反向把 $M:A arrow B$ 弱化后应用于 $x$。两式分别由 $beta,eta$ 互为逆。$bold(1) arrow B$ 直接用 $Gamma tack.r N:B$ 表示。对柯里化后的箭头，复合逐情形如下，右侧自由参数一律来自 $Gamma$。
$
  A arrow B arrow C &quad (N,M) mapsto lambda x . N(M x), \
  bold(1) arrow B arrow C &quad (N,M) mapsto N M, \
  A arrow bold(1) arrow C &quad (N,star) mapsto lambda x . N, \
  bold(1) arrow bold(1) arrow C &quad (N,star) mapsto N.
$
目标是 $bold(1)$ 时只有唯一箭头。公式对象的恒等为 $lambda x . x$，终对象的恒等为 $star$。因此所得复合与 Murfet–Troiani 定义 3.1 的写法一致。其定义 3.7 用 $Q=[Gamma]$ 的自由带类型变量集来限定箭头。引理 3.6 保证每一这样的箭头类都有自由变量落在 $Q$ 内的代表。上下文内的 $beta eta$ 商与全体项的商在这些代表上相符，因为共同的 $beta eta$ 正规形可由保型且保持自由变量范围的收缩得到。原文定理 4.49 的右列使用这一正规形性质。故柯里化给出严格同构 $K_(Gamma):cal(D)_(Gamma)^T ≅ cal(L)_(Q)$。@gmz

== 与原相继式证明的逐规则比较 <gmz-original-comparison>

现在令 $Gamma$ 没有重复的带类型变量，这是原文定义 4.14 的假设。同一个公式可以出现在多个不同的参数声明中。带类型标签由原名称及其类型共同确定，本文为不同标签选取不同的上下文变量。将原子公式认作原子类型、蕴涵认作箭头。原文定义 2.41 的对象 $A$ 送到 $pi_(A)$，其形式对象 $bold(1)$ 送到 $gbId_(Gamma)$。原文的箭头 $A arrow B$ 用 $Gamma tack.r A arrow B$ 的证明表示，$bold(1) arrow B$ 用 $Gamma tack.r B$ 的证明表示。下面定义这些证明在本文相继式语法中的读法。@gmz

先依原文定义 4.4 和引理 4.2 选好标记的前证明。读取中间相继式时，以位置记录每个假设，沿各推理的假设来源配对这些位置。这样即使中间前件出现同名标签，也可为各位置使用新鲜名字。末相继式采用固定的 $Gamma$。定义递归如下。

- 原文初始规则取其假设的变量证明。原文的弱化和交换沿相应位置投影或置换再索引；原文收缩沿将两个被合并的前提位置送到同一结论变量的替换再索引。
- 对原文切的两个前提 $Xi tack.r a:A$、$Delta,x:A,Theta tack.r k:B$，先把 $a$ 沿结论上下文到 $Xi$ 的位置投影弱化。将 $k$ 再索引到结论上下文。这个结构推导的 $x$ 分量取弱化后的 $a$，其他分量取相应位置变量。按重构方程，它是一个截面切及位置替换的复合。
- 对原文蕴涵右引入，将要消去的假设移到末尾，再用本文右规则。
- 对原文蕴涵左引入，前提为 $Xi tack.r a:A$、$Delta,x:B,Theta tack.r k:C$，结论前件含新函数假设 $y:A arrow B$ 及来自两前提的保留位置。先将 $a$ 弱化到结论前件，用该处的变量 $y$ 作 $E(y,a)$。将 $k$ 沿以 $E(y,a)$ 为 $x$ 分量、其余为保留位置变量的结构推导再索引。

记这一读法为 $I$。对前证明作归纳。在每个中间相继式，将 $F_(gbHead)I$ 的位置变量按原标签改名，同名的带类型变量在这一步取为同一变量。归纳断言是所得项为定义 4.4 的后件项。具体地，原文切在像中执行 $k[x ↦ a]$，收缩把第二个变量换成第一个，交换只改变对应位置。蕴涵右引入译为抽象。蕴涵左引入执行 $k[x ↦ (y a)]$，因为 $F_(gbHead)(E(y,a))$ 是普通应用。良标记使被消去的内部变量标签与其他来源分离，因此代入及抽象与按位置改名相容，绑定名的选择由 $alpha$ 同余处理。末相继式的标签无重复，项像在 $Gamma$ 中直接比较。这一归纳与原文式 (4.2)–(4.8) 对应。@gmz

由原文命题 4.16，$I$ 的项像对原文证明等价有定义。本文的简单类型命题反映该项等式，故 $I$ 在本文的局部等式商上有定义。对 $A arrow B$ 的代表，先读成 $Gamma tack.r m:A arrow B$，再在 $Gamma . A$ 取 $E(m[pi_(A)],q_(A))$，配上 $pi_(A)$ 得到切片箭头。对 $bold(1) arrow B$，直接把 $I$ 的像配到 $gbId_(Gamma)$。到 $bold(1)$ 取唯一箭头。这样定义 $J_(Gamma):cal(S)_(Gamma) arrow cal(D)_(Gamma)^S$。

这个比较保持原文复合。原文定义 2.41 中，公式箭头的 $pi\{x\}$ 是将原证明与两个初始规则形成的蕴涵左引入相切所得的消柯里化，项像为 $M x$。将两个消柯里化后的证明切合，再交换并收缩两份 $Gamma$，对项执行第二项中的代入并将两组保留变量逐一合并。最后的右引入得到 $lambda x . N(M x)$，正是切片复合。源为 $bold(1)$ 而中间对象为公式时，同一切与合并得到 $N M$。中间对象为 $bold(1)$ 而源为公式时，原文弱化及右引入得到常值抽象 $lambda x . N$。源和中间对象均为 $bold(1)$ 时，原箭头不变。目标为终对象时，复合唯一。公式恒等的初始、弱化及右引入译为 $lambda x . x$。所以在各类箭头上有
$ K_(Gamma) compose F_(Gamma)^(gbHead) compose J_(Gamma) = F_(Gamma)^(gbMT), $
其中 $F_(Gamma)^(gbMT)$ 是 Murfet–Troiani 定理 4.15 的翻译。左边前两个函子已经证明是同构，右边由该定理是同构，故 $J_(Gamma)$ 也是同构。@gmz

逆向比较亦可给出具体代表。将本文的切片箭头译成简单类型项，再依据源对象是否为公式作柯里化。把所得的 $Gamma tack.r t:C$ 递归写成原文前证明。变量用初始、弱化及交换，抽象用右引入。应用 $N M$ 先用两个初始规则和蕴涵左引入形成 $y:A arrow B,x:A tack.r B$，再将 $N$、$M$ 各切入相应位置，最后交换并收缩两份参数。由原文项标注的切与蕴涵规则，归纳得到该前证明的项像为 $t$。原文命题 4.16 使代表的选取对 $beta eta$ 类相容，故这确实给出 $J_(Gamma)$ 的逆。原文定理 4.49 进一步为这些共同的等价类给出原文正规前证明的代表。该正规形结论以原文的初始、结构及逻辑规则来陈述。@gmz
