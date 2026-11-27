= HoTT 与依赖相继式演算 <dependent-syntax>

== 严格同构定理 <cwf-iso>

固定理论 $bb(H)$ 为内涵型依赖类型论，带 $Π,Σ,upright("Id")$、一个 Tarski 宇宙 $cal(U)$ 和公理式单价性。$Π$ 有判断性 $β,η$，$Σ$ 采用依赖消去与判断性 $β$，$upright("Id")$ 采用一般形式的路径归纳 $J$ 与判断性 $β$。宇宙对这三种类型构造闭合。单价性由一个闭项公理给出。@dependent-terms 固定这些规则的具体形式。路径归纳、依赖和类型及公理式单价沿用 HoTT Book 的相关规则，本节具体选择 Tarski 宇宙与解码规则。 @hott-book

*定理。* @dependent-sequents 与 @dependent-conversions 独立给出的单后件依赖相继式演算 $sans("SC")_(bb(H))$，按其局部转换生成的判断等式取商后，与 $bb(H)$ 的依赖 $λ$ 语法构成严格的带结构 CwF 同构
$
F:cal(S)_(bb(H))≅_(upright("CwF"))cal(L)_(bb(H)):G.
$
$F,G$ 严格保持上下文扩张、类型与项的再索引、$Π,Σ,upright("Id"),cal(U)$ 的指定结构和单价公理。其中相继式一侧的消去运算由逻辑左规则与显式切定义。对同一上下文和结论类型中的证明 $π_(1),π_(2)$，有
$
π_(1)∼_(upright("loc"))π_(2)
quad ⟺quad
F(π_(1))≡_(bb(H))F(π_(2)).
$
证明还给出类型、项和替换各自的逆向翻译。结论中的严格性指往返在语法商上等于恒等映射。

这里只比较固定理论的两套语法。局部转换以等式使用，正规形、定向系统的终止性与合流性，以及所有切的消去均留在定理范围之外。数学叙述采用外部集合论，语法商的元素是判断等价类。对象语言中的 $upright("Id")$ 及其迭代仍是类型，路径仍是项。

== 依赖 λ 语法 <dependent-terms>

=== 上下文、替换和判断等式 <dependent-substitution>

$sans("TT")_(bb(H))$ 采用带类型和动机标注的语法，上下文为有限依赖望远镜。项语法含变量、下列构造和公理项。每个构造把类型参数、动机和分支作为实参记录，绑定处按 $α$ 改名识别。转换用同一表达式在判断相等的类型或上下文中重判。项的语法记录构造实参，转换推导本身无项构造符。

替换 $σ:Δ→(x_(1):A_(1),…,x_(n):A_(n))$ 是依次良类型的项元组。第 $i$ 项的类型是 $A_(i)$ 对前 $i-1$ 项作避免捕获的同时替换所得的类型。$X[σ]$ 是元语法运算，递归进入所有类型标注、动机及分支，在绑定处提升替换。类型、项与替换的判断等式由下列计算规则与有类型同余生成，对称、传递、转换和同时替换均可使用。上下文等式逐前缀比较对应声明的类型。替换等式逐分量比较，后续分量按前缀等式转换其类型。

空上下文记作 $1$，扩张记作 $Γ.A$。记
$
π_(A):Γ.A→Γ,quad quad q_(A):A[π_(A)],quad quad
s_(t)=⟨upright("id")_(Γ),t⟩,quad quad
σ^(+A)=⟨σ∘π_(A[σ]),q_(A[σ])⟩ .
$
$s_(t)$ 的定义域为 $Γ$，$σ^(+A)$ 的定义域为 $Δ.A[σ]$。$⟨σ,t_(1),…,t_(n)⟩$ 表示逐次扩张元组。下文省略可由望远镜确定的投影、恒等和提升的下标。复合 $τ∘σ$ 先作用 $σ$。对元组逐分量作同时替换给出复合，其恒等和结合律以及类型与项再索引的函子律由同时替换递归得到。空元组、投影、末变量和元组扩张满足上下文扩张的泛性质，故判断等价类组成 CwF $cal(L)_(bb(H))$。

=== 类型与逻辑规则 <dependent-logic>

- *$Π$*。$A$ 为 $Γ$ 上的类型，$B$ 为 $Γ.A$ 上的类型。由 $b:B$ 于 $Γ.A$ 得 $λ b:Π(A,B)$。给定 $f:Π(A,B)$ 与 $a:A$，有 $sans("app")(f,a):B[s_(a)]$。
  $
  sans("app")(λ b,a)≡ b[s_(a)],
  quad quad λ(sans("app")(f[π],q))≡ f .
  $
- *$Σ$*。在同样的 $A,B$ 下，$a:A, b:B[s_(a)]$ 给出 $sans("pair")(a,b):P=Σ(A,B)$。令 $C$ 为 $Γ.P$ 上的类型。于 $Γ,x:A,y:B(x)$ 取 $d:C[⟨ π∘π,sans("pair")(x,y)⟩]$。给定 $u:P$，依赖消去 $sans("ind")_(Σ)(C,d,u):C[s_(u)]$ 满足
  $
  sans("ind")_(Σ)(C,d,sans("pair")(a,b))≡
  d[⟨upright("id")_(Γ),a,b⟩].
  $
- *$upright("Id")$*。$a,b:A$ 给出 $upright("Id")_(A)(a,b)$，$sans("refl")_(a):upright("Id")_(A)(a,a)$。记
  $
  Θ(A)=(Γ,x:A,y:A,e:upright("Id")_(A)(x,y)),
  quad quad r_(A)=⟨π_(A),q_(A),q_(A),sans("refl")_(q_(A))⟩:
  Γ.A→Θ(A).
  $
  $Θ(A)$ 中重复出现的 $A$ 以及 $x,y$ 的类型均由所在扩张确定。取 $C$ 为 $Θ(A)$ 上的类型，$d:C[r_(A)]$ 为 $Γ.A$ 上的项。给定 $p:upright("Id")_(A)(a,b)$，有
  $
  J(C,d;a,b,p):C[⟨upright("id")_(Γ),a,b,p⟩],
  quad quad
  J(C,d;a,a,sans("refl")_(a))≡ d[s_(a)].
  $
  等同性类型的额外判断计算等式仅为上述 $J β$。

=== 宇宙与公理式单价性 <tarski-univalence>

每个上下文有类型 $cal(U)$。$u:cal(U)$ 给出类型 $upright("El")(u)$。若 $u:cal(U)$ 于 $Γ$，$v:cal(U)$ 于 $Γ.upright("El")(u)$，且 $a,b:upright("El")(u)$ 于 $Γ$，有代码
$hat(Π)(u,v),hat(Σ)(u,v),hat(upright("Id"))(u,a,b):cal(U)$，满足
$
upright("El")(hat(Π)(u,v)) &≡
Π(upright("El")(u),upright("El")(v)), \
upright("El")(hat(Σ)(u,v)) &≡
Σ(upright("El")(u),upright("El")(v)), \
upright("El")(hat(upright("Id"))(u,a,b)) &≡ upright("Id")_(upright("El")(u))(a,b).
$
宇宙的原始代码规则为上列三项，分别表达对三种类型构造的封闭性。所有构造在上下文中可用。

#block(sticky: true)[为定义公理的闭类型，使用下列类型族。]
$
upright("isContr")(X)&=Σ_(c:X)Π_(z:X)upright("Id")_(X)(c,z), \
upright("fib")_(f)(y)&=Σ_(x:X)upright("Id")_(Y)(f(x),y)
&&(f:X→ Y), \
upright("isEquiv")(f)&=Π_(y:Y)upright("isContr")(upright("fib")_(f)(y)), \
upright("Equiv")(X,Y)&=Σ_(f:X→ Y)upright("isEquiv")(f).
$
恒等函数给出 $upright("idEquiv")_(X):upright("Equiv")(X,X)$。其纤维在 $y$ 处以 $(y,sans("refl")_(y))$ 为中心。对纤维中的对 $(x,p)$，沿 $p:x=y$ 用 $J$ 构造从该中心到 $(x,p)$ 的路径，对角分支是中心处的 $sans("refl")$。再用 $sans("ind")_(Σ)$ 对纤维中的一般项得到收缩路径。沿 $upright("Id")_(cal(U))(u,v)$ 作 $J$，取动机 $upright("Equiv")(upright("El")(u),upright("El")(v))$ 和对角分支 $upright("idEquiv")_(upright("El")(u))$，得到函数
$sans("idtoequiv")_(u,v):upright("Id")_(cal(U))(u,v)→upright("Equiv")(upright("El")(u),upright("El")(v))$。
#block(sticky: true)[指定一个闭项]
$
sans("ua"):upright("UAType")
= Π_(u:cal(U))Π_(v:cal(U))
upright("isEquiv")(sans("idtoequiv")_(u,v)).
$
在任意上下文中使用 $sans("ua")$ 即使用该闭项的弱化。这个常量没有专属的判断性计算规则。

== 依赖相继式语法 <dependent-sequents>

基本判断有上下文 $Γ sans("ctx")$、结构推导 $Δ→Γ$、类型形成 $Γ⊢ A sans("type")$，以及单后件的证明 $Γ⊢ t:A$。上下文由 $1$ 和 $Γ.A$ 生成。项 $t$ 是相继式的证明表达式。带索引的形成、转换和等式按最小同时推导关系理解。在同余中，先对齐已经判断相等的参数边界，再比较后续依赖参数。以下生成规则中的类型标注和良类型条件全部在这套判断中读取。

=== 显式结构推导与切 <dependent-cuts>

结构推导的原始构造如下。$t:A$ 于 $Γ$，$σ:Δ→Γ$。
$
upright("id")_(Γ):Γ→Γ,quad quad !_(Γ):Γ→1,quad quad
(τ,σ)⟼τ∘σ, \
π_(A):Γ.A→Γ,quad quad
s_(t):Γ→Γ.A,quad quad
σ^(+A):Δ.A[σ]→Γ.A .
$
证明的初始规则为末变量 $q_(A):A[π_(A)]$ 于 $Γ.A$。对类型或证明 $X$ 及匹配的结构推导 $ρ$，有显式推理节点 $X[ρ]$。对证明 $k:D$ 于 $Γ.A$，单变量切的实例给出 $k[s_(t)]:D[s_(t)]$ 于 $Γ$。该推理将切同时作用于结论的类型。若还有依赖于该变量的后续声明，通过逐声明提升 $s_(t)$ 对整个后缀再索引。

与切和初始规则相关的局部等式如下。等式记号 $∼$ 也用于上下文、结构推导和类型。除了范畴的单位律、结合律和 $ρ:Δ→1⇒ρ∼ !_(Δ)$，规定
$
X[upright("id")] &∼ X, &
(X[τ])[σ] &∼ X[τ∘σ], \
π_(A)∘ s_(t) &∼ upright("id")_(Γ), &
q_(A)[s_(t)] &∼ t, \
π_(A)∘σ^(+A) &∼ σ∘π_(A[σ]), &
q_(A)[σ^(+A)] &∼ q_(A[σ]), \
ρ &∼ (π_(A)∘ρ)^(+A)∘ s_(q_(A)[ρ])
&&(ρ:Δ→Γ.A).
$ <dep-structural-laws>
最后一条只分解目标望远镜的末次扩张；其中 $q_(A)[ρ]$ 的类型由第一行转换为 $A[π_(A)∘ρ]$。变量的提升等式的两侧类型由投影的提升等式对齐。

定义 $⟨σ,t⟩=σ^(+A)∘ s_(t)$，其中 $t:A[σ]$ 于 $Δ$。由 (@dep-structural-laws[]) 得到
$
π_(A)∘⟨σ,t⟩∼σ,quad quad
q_(A)[⟨σ,t⟩]∼ t,quad quad
⟨π_(A)∘ρ,q_(A)[ρ]⟩∼ρ.
$ <dep-comprehension-laws>
例如第一个等式先把投影移过提升，再用 $π_(A[σ])∘ s_(t)∼upright("id")$。第二个等式依次应用变量的提升与切等式。于是 $⟨σ,t⟩∘ρ∼⟨σ∘ρ,t[ρ]⟩$，两侧的投影与末变量相同，由 (@dep-comprehension-laws[]) 得等式。也得到 $s_(t)∼⟨upright("id"),t⟩$、$upright("id")_(Γ.A)∼⟨π_(A),q_(A)⟩$ 和 $σ^(+A)∼⟨σ∘π,q⟩$。提升保持恒等与复合，同样由比较这两个分量得到。任意良类型的变量重命名可用这些扩张配出。弱化是投影。交换需要两个可互换的声明，收缩要求被识别的两项有同一类型，后续声明沿相应的结构推导再索引。例如在共同前缀可形成的 $A,B$ 的两个声明可交换。收缩两个同类型的声明用 $⟨π_(A),q_(A),q_(A)⟩:Γ.A→Γ.A.A[π_(A)]$。

称投影或单变量切的结构推导以及它们沿有限后缀的提升为*基本结构步*。每个结构推导都等于基本结构步的复合。对目标 $1$，终态射等于沿源上下文逐一投影，由唯一性得等式。对目标 $Γ.A$，取 $τ=π_(A)∘ρ, t=q_(A)[ρ]$。由 (@dep-structural-laws[]) 得 $ρ∼ τ^(+A)∘ s_(t)$。按目标长度归纳分解 $τ$，再用提升保持复合，即得到所需分解。空复合表示恒等。故 $X[ρ]$ 可以按结构等式展开为单步再索引的串联。元组由 (@dep-comprehension-laws[]) 逐声明导出。

=== 类型形成与右规则 <dependent-introduction>

$Π,Σ,upright("Id"),cal(U),upright("El")$ 按 @dependent-terms 的形成前提作为原始形成规则。$λ,sans("pair"),sans("refl")$ 是右规则。另有三条宇宙代码规则及一个闭公理 $sans("ua")_(sans(S))$。这些形成、右规则和代码规则的前提使用 @dependent-cuts 的显式结构语法，例如配对右规则的第二个证明为 $Γ⊢ b:B[s_(a)]$。

=== 左规则及其主假设 <dependent-left-rules>

以下三条主假设左规则记作 $H_(D)$。$D$ 统称各条规则的参数。给定 $Γ$ 上的参数及其绑定前提，$P_(D)$ 是主公式，末变量 $q$ 是其指定左侧假设。规则的结论统一写成
$
Γ.P_(D)⊢ H_(D):R_(D).
$

- *$Π_(L)$。* 给定 @dependent-logic 的 $A,B$ 及 $Γ⊢ a:A$，主公式与后件为
  $
  P_(D)=Π(A,B),quad quad R_(D)=B[⟨π,a[π]⟩].
  $
- *$Σ_(L)$。* 给定同样的 $A,B$，在 $Γ.P_(D)$ 形成动机 $C$，在 $Γ,x:A,y:B(x)$ 取分支 $d:C[m]$。这里
  $
  P_(D)=Σ(A,B),quad quad R_(D)=C,
  quad quad m=⟨π∘π,sans("pair")(x,y)⟩.
  $
- *$upright("Id")_(L)$。* 在 $Γ$ 取 $a,b:A$，在 $Θ(A)$ 取动机 $C$，在 $Γ.A$ 取分支 $d:C[r_(A)]$。这里
  $
  P_(D)=upright("Id")_(A)(a,b),quad quad R_(D)=C[δ_(a,b)],
  $
  其中 $δ_(a,b)=⟨π,a[π],b[π],q⟩:Γ.P_(D)→Θ(A)$。

所有元组符号在这里均由 (@dep-comprehension-laws[]) 的结构构造展开。以 $Σ_(L)$ 的分支索引为例，在 $Γ,x:A,y:B(x)$ 中，$s_(x)∘π_(A)∘π_(B)∼π_(B)$ 使末变量 $y$ 具有配对右规则需要的类型。$r_(A),δ_(a,b)$ 的末分量使用 @dependent-commutation 的 $upright("Id")$ 形成交换式 (@dep-formation-exchange[]) 对齐。该组式子及其推广只需结构、形成、右规则和代码，可以先于左规则检查。各左规则保留其主假设。更早的假设可通过投影访问，复用一个假设可通过结构推导完成。对任一上述左规则再设延续式规则。它还接收 $Γ.P_(D).R_(D)⊢ k:K$，给出
$
Γ.P_(D)⊢ L_(D)(k):K[s_(H_(D))].
$
后件的类型可以依赖左规则提供给延续的结果。该规则与 $H_(D)$ 的联系由下面的局部切展开给出。

#block(sticky: true)[对任意 $Γ⊢ u:P_(D)$，记]
$
E_(D)(u)=H_(D)[s_(u)]:R_(D)[s_(u)].
$ <dep-derived-eliminator>
它是左规则与一次单变量切的组合。它的三种后件分别为 $B[s_(a)]$、$C[s_(u)]$ 和 $C[⟨upright("id"),a,b,u⟩]$，这里使用了 (@dep-comprehension-laws[])。这为 @dependent-introduction 的 $sans("ua")_(sans(S))$ 给出闭类型的完整定义。展开 @tarski-univalence 的派生表达式，把其中 $sans("app"),sans("ind")_(Σ),J$ 各自写成 (@dep-derived-eliminator[])，其余用本演算的形成和右规则。闭公理的类型只使用逻辑与宇宙部分，可在加入公理之前形成。

== 局部转换 <dependent-conversions>

$∼_(upright("loc"))$ 是 @dependent-cuts 的等式和本节各式生成的最小有类型同余，包含相应的判断转换。每条生成式只用相继式的形成、右规则、左规则和显式结构推导写成，参数可以代入任意良类型子推导。

=== 切与逻辑规则的交换 <dependent-commutation>

对每个类型形成、右规则和代码构造 $K$，给出交换式
$
K(D)[ρ] ∼ K(D[ρ])
$ <dep-formation-exchange>
其中 $ρ:Δ→Γ$ 为基本结构步。参数沿其所在望远镜提升 $ρ$ 后再索引。这里 $D$ 表示构造的全部参数。下列各项指定需提升的参数，未列出的非闭参数沿 $ρ$ 再索引。

- $Π(A,B)$、$Σ(A,B)$ 的 $B$ 沿 $ρ^(+A)$ 提升。
- $λ_(A,B)b$ 的 $B,b$ 沿 $ρ^(+A)$ 提升。$sans("pair")_(A,B)(a,b)$ 只提升 $B$。
- $upright("Id")_(A)(a,b)$、$sans("refl")_(A)(a)$、$upright("El")(u)$、$hat(upright("Id"))(u,a,b)$ 的参数均沿 $ρ$ 再索引。$cal(U)$ 的参数为空。
- $hat(Π)(u,v)$、$hat(Σ)(u,v)$ 的 $v$ 沿 $ρ^(+upright("El")(u))$ 提升。

例如配对的 $b[ρ]$ 可重判于 $B[ρ^(+A)][s_(a[ρ])]$，使用由 (@dep-comprehension-laws[]) 得到的恒等式
$
s_(t)∘ρ ∼ ρ^(+A)∘ s_(t[ρ])quad quad (t:A).
$ <dep-section-lift-exchange>
#block(sticky: true)[对基本结构步 $ρ$ 另给出左规则交换式]
$
H_(D)[ρ^(+P_(D))] ∼ H_(D[ρ]) .
$ <dep-head-exchange>
$Π_(L)$ 的 $B$ 沿 $ρ^(+A)$ 再索引，其他参数在基底再索引。$Σ_(L)$ 的 $C$ 沿 $ρ^(+P_(D))$，分支 $d$ 沿 $ρ$ 在 $A,B$ 上的两次提升再索引。$upright("Id")_(L)$ 的 $C$ 沿 $Θ(A)$ 中三个声明依次提升，分支 $d$ 沿 $ρ^(+A)$ 再索引。主公式经 (@dep-formation-exchange[]) 转换为 $P_(D[ρ])$。

这些式子的两端类型可在相继式一侧对齐。基本结构步的提升仍是基本结构步，所需的 (@dep-formation-exchange[]) 均可直接实例化。对宇宙代码规则的 $v$ 再索引，先用 $upright("El")$ 的 (@dep-formation-exchange[]) 对齐扩张中的类型。$Π_(L)$ 的两端都对应把 $B$ 实例化在再索引后的 $a$ 与主上下文中，由 (@dep-comprehension-laws[]) 和 (@dep-section-lift-exchange[]) 得到。$Σ_(L)$ 的分支类型用 $ρ^(+P_(D))∘ m'=m∘ρ^(+(A,B))$ 对齐，其中 $m'$ 以再索引后的参数构造。该等式的前缀分量是 $ρ$ 作用于原前缀，末分量是 (@dep-formation-exchange[]) 的配对再索引。对 $upright("Id")_(L)$，记 $ρ^(Θ):Θ(A[ρ])→Θ(A)$ 为沿三个声明的提升。逐分量有
$
ρ^(Θ)∘ r_(A[ρ]) ∼ r_(A)∘ρ^(+A),
quad quad
ρ^(Θ)∘δ_(a[ρ],b[ρ])
∼δ_(a,b)∘ρ^(+P_(D)).
$ <dep-identity-index-exchange>
第一式的新增分量是同一个末变量两次及其反身项，第二式是 $a[ρ],b[ρ]$ 的弱化及主假设变量。由 (@dep-structural-laws[])、(@dep-comprehension-laws[]) 和 $sans("refl")$ 的 (@dep-formation-exchange[]) 得到这些分量的等式。因此动机、对角分支与结论的依赖索引均得到对齐。

(@dep-formation-exchange[]) 由基本结构步的分解和提升保持复合推广到任意结构推导。证明是对分解长度归纳，用 $X[τ∘σ]∼ X[τ][σ]$ 逐次移动再索引。先得到该推广，再以同样方式推广 (@dep-head-exchange[])。闭公理的各次使用按 $sans("ua")_(sans(S))[!_(Γ)]$ 定义，其再索引稳定性来自终态射唯一性。

#block(sticky: true)[对延续式规则规定一条局部转换]
$
L_(D)(k) ∼ k[s_(H_(D))].
$ <dep-continuation-expansion>
由 (@dep-section-lift-exchange[])、(@dep-head-exchange[])、(@dep-continuation-expansion[]) 得到延续式左规则的提升交换式。具体地，沿 $ρ^(+P_(D))$ 再索引 (@dep-continuation-expansion[]) 的右侧，将切移过提升，得到 $k$ 沿 $ρ^(+P_(D))$ 在 $R_(D)$ 上的进一步提升再索引，然后切入 $H_(D[ρ])$。再用 (@dep-continuation-expansion[]) 即为再索引后的延续式左规则。

=== 主切、Π 的展开与宇宙解码 <dependent-principal-cuts>

规定以下三个主切转换。符号 $D_(Π),D_(Σ),D_(upright("Id"))$ 按 @dependent-left-rules 携带相应参数。$D_(Π)$ 的参数含 $a:A$，$D_(upright("Id"))$ 的两个端点均为 $a$。
$
H_(D_(Π))[s_(λ b)]
&∼ b[s_(a)], \
H_(D_(Σ))[s_(sans("pair")(a,b))]
&∼ d[⟨upright("id"),a,b⟩], \
H_(D_(upright("Id")))[s_(sans("refl")_(a))]
&∼ d[s_(a)].
$ <dep-beta-cuts>
第三式的左侧后件类型为 $C[δ_(a,a)∘ s_(sans("refl")_(a))]$，而
$δ_(a,a)∘ s_(sans("refl")_(a))∼ r_(A)∘ s_(a)$ 由 (@dep-comprehension-laws[]) 和 (@dep-formation-exchange[]) 逐分量得到。第二式用 $s_(sans("pair")(a,b))∼ m∘⟨upright("id"),a,b⟩$ 对齐类型。对第一式，$B[⟨π,a[π]⟩][s_(λ b)]∼ B[s_(a)]$。

主切也可作用于延续式规则。对 (@dep-beta-cuts[]) 任一行写 $w$ 为切入的右规则证明，$b_(0)$ 为该行的右侧，先展开 (@dep-continuation-expansion[])，再用 (@dep-beta-cuts[]) 与配对的复合律，即得
$
L_(D)(k)[s_(w)] ∼ k[⟨ s_(w),b_(0)⟩].
$ <dep-continuation-principal-cut>
对任意 $ρ:Δ→Γ.P_(D)$，(@dep-structural-laws[]) 与 (@dep-head-exchange[]) 给出另一条切交换
$H_(D)[ρ]∼ H_(D[π∘ρ])[s_(q[ρ])]$。
该式把任意上下文的变化分解为参数的再索引及针对主公式的一次切。

#block(sticky: true)[$Π$ 的判断性展开规定为]
$
λ(E_((A[π_(A)], B[π_(A)^(+A)], q_(A)))(f[π_(A)])) ∼ f
quad quad (f:Π(A,B)).
$ <dep-product-eta>
在 (@dep-product-eta[]) 中，$π_(A)^(+A)$ 的定义域是 $(Γ.A).A[π_(A)]$，用于再索引 $B$。函数体类型为 $B$，由 $π_(A)^(+A)∘ s_(q_(A))∼upright("id")_(Γ.A)$ 对齐。式 (@dep-product-eta[]) 是一条生成式。

宇宙的三条解码转换是把 @tarski-univalence 的三种代码分别代入 $upright("El")$ 后，用相继式的对应形成规则替换这对相邻构造。即
$
upright("El")(hat(Π)(u,v)) &∼ Π(upright("El")(u),upright("El")(v)), \
upright("El")(hat(Σ)(u,v)) &∼ Σ(upright("El")(u),upright("El")(v)), \
upright("El")(hat(upright("Id"))(u,a,b)) &∼ upright("Id")_(upright("El")(u))(a,b).
$ <dep-universe-decoding>
对 $Σ_(L)$ 和 $upright("Id")_(L)$ 使用 (@dep-head-exchange[]) 的结构交换与 (@dep-beta-cuts[]) 的主切。将任意延续融合进它们的消去分支会要求进一步的判断等式，本演算中的延续由 (@dep-continuation-expansion[]) 表示。

由 (@dep-structural-laws[])、(@dep-comprehension-laws[])，相继式的上下文、结构推导、类型和证明按 $∼_(upright("loc"))$ 取商形成上下文 CwF $cal(S)_(bb(H))$。它的再索引由显式节点给出。将 (@dep-derived-eliminator[]) 的实例指定为一般消去结构。由 (@dep-section-lift-exchange[])、(@dep-head-exchange[])，一般消去满足严格再索引律
$
E_(D)(u)[ρ] ∼ H_(D)[ρ^(+P_(D))][s_(u[ρ])] ∼ E_(D[ρ])(u[ρ]).
$ <dep-elimination-exchange>
(@dep-beta-cuts[])、(@dep-product-eta[]) 给出该结构的计算规则，(@dep-formation-exchange[])、(@dep-universe-decoding[]) 给出其余结构的稳定性和宇宙解码，$sans("ua")_(sans(S))$ 给出指定闭项。因此 $cal(S)_(bb(H))$ 具备 @dependent-terms 指定的所有 HoTT 结构。

== 双向翻译 <dependent-translations>

=== 从相继式到依赖 λ <dependent-reading>

下列条目定义 $F$ 的递归解释。

- 空上下文、扩张、类型形成、右规则、代码和闭公理按名字对应。末变量解释为目标望远镜的末变量。
- 显式结构推导 $upright("id"),!,∘,π,s,(-)^(+)$ 分别解释为 @dependent-substitution 的恒等元组、空元组、同时替换复合、前缀投影、截面和提升。$F(X[ρ])=F(X)[F(ρ)]$，右侧执行元语法替换。
- 记 $E^(sans(T))$ 为 $sans("app"),sans("ind")_(Σ),J$ 的相应项构造，令
  $
  F(H_(D))=E^(sans(T))_(F(D)[π])(q).
  $ <dep-read-head>
  上式的后件位于 $F(Γ).F(P_(D))$。参数沿 $π$ 的绑定提升按 @dependent-commutation 进行。主证明是当前上下文的末变量。
- $F(L_(D)(k))=F(k)[s_(F(H_(D)))]$。

(@dep-read-head[]) 的类型可逐条核对。在 $Π_(L)$，它是 $B[π^(+A)][s_(a[π])]=B[⟨π,a[π]⟩]$。在 $Σ_(L)$，它是 $C[π^(+P_(D))][s_(q)]=C$，因为 $π^(+P_(D))∘ s_(q)=upright("id")$。在 $upright("Id")_(L)$，把沿 $π$ 提升过的动机实例化在 $a[π],b[π],q$，合成的元组正是 $δ_(a,b)$。其中等式发生在 $cal(L)_(bb(H))$，为简便略去各参数上的 $F$。这也说明各派生消去的像是
$
F(E_(D)(u))≡ E^(sans(T))_(F(D))(F(u)).
$ <dep-read-elimination>
具体地，将 (@dep-read-head[]) 同时替换 $s_(F(u))$。基底投影与该截面复合为恒等，末变量变为 $F(u)$。在绑定参数中，提升保持复合，所以动机与分支回到 $F(D)$。

可靠性由对形成、转换及等式的同时归纳给出。对结构等式 (@dep-structural-laws[])，使用同时替换与望远镜元组的规律。对 (@dep-formation-exchange[])，使用元语法替换进入构造实参的定义。对 (@dep-head-exchange[])，在 (@dep-read-head[]) 中替换 $F(ρ)^(+)$。末变量被送到末变量，基底参数沿 $π∘ F(ρ)^(+)=F(ρ)∘π$ 替换，绑定参数用复合提升，结果即 (@dep-head-exchange[]) 右侧的像。(@dep-continuation-expansion[]) 在翻译后是同一表达式。(@dep-beta-cuts[]) 和 (@dep-product-eta[]) 由 (@dep-read-elimination[]) 变成 @dependent-logic 的三条 $β$ 与一条 $η$。(@dep-universe-decoding[]) 变成 @tarski-univalence 的解码等式。同余与边界转换在目标中同样可用。公理的类型先用这些检查在无公理的部分比较，因 (@dep-read-elimination[]) 与各形成、右规则的对应，$sans("ua")_(sans(S))$ 的闭类型翻译为 $upright("UAType")$。加入公理后，同一归纳再包含常量的对应与其弱化。由此 $F$ 在各判断商上有定义，且为严格的带结构 CwF 态射。

=== 从依赖 λ 到相继式 <dependent-insertion>

上下文逐声明翻译，变量解释为声明位置的末变量经后续投影弱化所得的证明。项元组逐分量用 (@dep-comprehension-laws[]) 扩张。类型形成、右规则、宇宙代码和闭公理分别解释为相继式对应规则。给定各规则参数的翻译，三种消去解释为
$
G(E^(sans(T))_(D)(u))=E_(G(D))(G(u))
=H_(G(D))[s_(G(u))].
$ <dep-insert-elimination>
由 (@dep-derived-eliminator[]) 的后件与 @dependent-logic 的后件对应，这一定义适合解释带依赖索引的规则。

以下代换引理用于良类型性和对判断等式的保持。设 $Γ$ 已解释到 $overline(Γ)$，给定 $ρ:Δ→overline(Γ)$ 为任意相继式结构推导。按 $ρ$ 的分量解释 $Γ$ 的变量，于 $Δ$ 解释 $Γ$ 中的表达式 $X$，所得项或类型等于 $G(X)[ρ]$。这里各分量为 $Γ$ 的声明所对应的投影弱化变量沿 $ρ$ 再索引。证明按表达式归纳。对末变量，等式是 $q[⟨σ,t⟩]∼ t$，对较前变量，用 $π∘⟨σ,t⟩∼σ$ 递归取得对应分量。遇到绑定，用提升的两个分量说明变量环境扩张为旧环境的弱化加新末变量。类型形成、右规则和代码分别用 (@dep-formation-exchange[]) 的推广式，消去用 (@dep-elimination-exchange[])。闭公理用 $!∘ρ∼!$。

把该归纳与有类型判断的归纳结合时，先解释声明或构造的各个前提，再处理它们的实例化边界。边界用代换引理对已经给定的类型、动机或分支递归，所得等式供下一条形成规则使用。特别地，解释替换元组时，先解释前缀，再用代换引理把下一个分量的类型转换为沿前缀再索引的声明类型，然后使用 (@dep-comprehension-laws[]) 扩张。取 $ρ=G(σ)$ 时，由 (@dep-comprehension-laws[]) 知其分量依次为 $G(σ_(i))$。用这些分量解释 $X$ 的递归，就是对执行 TT 同时替换后的 $X[σ]$ 作解释。变量处直接取分量，构造处替换进入全部标注与前提，在绑定处两边都将原分量弱化并添上新末变量。因此
$
G(X[σ]) ∼ G(X)[G(σ)].
$ <dep-insertion-substitution>
这一步比较的是 TT 执行同时替换后的表达式与 SC 中的显式再索引。复合的保持用 (@dep-insertion-substitution[]) 逐分量计算，再用 (@dep-comprehension-laws[]) 的唯一性。TT 的恒等和投影元组分别由当前全部变量和前缀变量组成，翻译后各分量与 SC 的恒等和投影相同。空元组对应终态射。这也给出截面、提升及末变量的严格保持。

对 TT 判断等式的基本规则，(@dep-beta-cuts[]) 与 (@dep-insertion-substitution[]) 保持三条计算等式，(@dep-product-eta[]) 保持 $Π η$，(@dep-universe-decoding[]) 保持解码等式。其他规则由有类型同余、转换和 (@dep-insertion-substitution[]) 保持。公理的闭类型先在无公理的部分解释，由 (@dep-insert-elimination[]) 和公理类型的展开得到 @dependent-left-rules 的闭类型。然后加入对应的闭项解释。因此 $G$ 在各判断商上有定义，并严格保持 CwF 的再索引与指定结构。特别地，若 $t≡_(bb(H))u$，则 $G(t)∼_(upright("loc"))G(u)$。

== 往返、忠实性与高阶路径 <dependent-inverses>

=== 依赖 λ 的往返

$F G=upright("id")_(cal(L)_(bb(H)))$ 由语法归纳得到。变量的投影弱化译回望远镜中的原变量。上下文与替换由扩张归纳，类型形成、右规则、代码和公理直接由各自参数的归纳假设。三种消去用 (@dep-insert-elimination[]) 再用 (@dep-read-elimination[])，恢复 TT 的原消去及其动机、分支与主证明。转换沿已证明保持的判断等式进行。

=== 相继式的往返

对判断中的表达式及其参数作同时归纳。给定对 $D$ 各参数的归纳假设，包括动机与分支等有绑定的前提，由 (@dep-read-head[])、(@dep-insert-elimination[]) 和 (@dep-insertion-substitution[])，主假设左规则的往返为
$
G F(H_(D)) ∼ H_(D[π])[s_(q)]
 ∼ H_(D)[π^(+P_(D))][s_(q)]
 ∼ H_(D) .
$ <dep-head-roundtrip>
第二步用 (@dep-head-exchange[])，第三步用 $π^(+P_(D))∘ s_(q)∼⟨π,q⟩∼upright("id")_(Γ.P_(D))$ 和 (@dep-structural-laws[])。故三种主假设左规则逐条得到恢复。延续式规则的往返用 (@dep-insertion-substitution[]) 将 $F$ 执行的替换译回显式切，再用 (@dep-head-roundtrip[]) 与 $k$ 的归纳假设得到 $k[s_(H_(D))]$，最后用 (@dep-continuation-expansion[]) 得 $L_(D)(k)$。

显式再索引节点的往返由 (@dep-insertion-substitution[]) 和其两个参数的归纳假设得到。结构推导的情形按目标望远镜分量比较即可验证。对 $upright("id"),!,π,s,(-)^(+)$，$F$ 读出的元组正是各自的分量，$G$ 再配回去，由 (@dep-comprehension-laws[]) 得到原结构推导。对复合，$G$ 保持复合且两个因子满足归纳假设。上下文扩张、形成、右规则、代码及常量均由相应的递归定义恢复。故 $G F=upright("id")_(cal(S)_(bb(H)))$。

=== 证明等式的刻画

对同一相继式的两个证明，若 $π_(1)∼_(upright("loc"))π_(2)$，@dependent-reading 给出 $F(π_(1))≡_(bb(H))F(π_(2))$。反向用 @dependent-insertion 保持该等式，得到 $G F(π_(1))∼_(upright("loc"))G F(π_(2))$，再用 (@dep-head-roundtrip[]) 所在的往返归纳得到原证明的局部等式。任意 TT 项、类型和替换均有由 $G$ 指定的原像。这证明了 @cwf-iso 的严格同构及等式刻画。

高阶等同性的保留可按迭代深度陈述。若 $p,q:upright("Id")_(A)(a,b)$，则
$
F (upright("Id")_(upright("Id")_(A)(a,b))(p,q))=
upright("Id")_(upright("Id")_(F(A))(F(a),F(b)))(F(p),F(q))
$
在相应的语法商上成立。因为 $F$ 严格保持 $upright("Id")$ 的形成、项和 $J$，同一论证适用于任意有限深度的迭代。这里的路径由相应类型上的项双射传递，其端点和再索引也同时传递。


== 依赖签名的限制与扩张 <signature-fragments>

*推论。* @cwf-iso 的双向翻译可依次用于依赖 $Pi$、依赖 $Pi,Sigma,upright("Id")$，以及再加入 Tarski 宇宙和公理式单价性后的签名。每一步分别以该签名的形成及计算规则生成两侧语法商。

为允许在无宇宙的 $Pi$ 片段中写出实质的依赖，可固定一组带参数的原始类型族，两侧用相同的形成前提及参数再索引规则解释它们。例如给定 $O$ 和已声明的类型族 $x:O tack.r B(x) sans("type")$，可在 $f:Π_(x:O)B(x),a:O$ 下形成 $B(a)$。相继式用 $f$ 实例化函数左规则的主变量，得到后件 $B(a)$ 的证明。对族符号，翻译保持参数，并把相继式的局部交换 $B(a)[rho]∼ B(a[rho])$ 读作元语法替换。加入这种参数不需要先引入宇宙。

对仅有 $Pi$ 的签名，带头的应用切、依赖替换和两条函数计算已在 @dependent-left-rules、@dependent-principal-cuts 与 @dependent-translations 的对应分支中闭合。加入 $Sigma,upright("Id")$ 后，形成、分支动机及计算规则只用已列出的三个类型构造。尤其 $J$ 的对角分支和主参数都是结构元组，@dependent-commutation 的逐分量等式使它们沿替换对型，故这一步也可在无宇宙的签名中独立执行。最后加入 @tarski-univalence 的形成、代码解码及闭公理项。单价闭项的类型由前三种类型构造和宇宙写成，先解释这个类型，再加入公理项。直接检查可知，每个片段的往返证明只使用相应签名的构造及同余。不额外添加原始族符时，最终签名就是 @cwf-iso 固定的理论。

从单变量替换生成同时替换也是 SSC 研究的核心问题。Kaposi 与 Xie 对其单一替换演算研究了更小的结构等式集。本文的结构呈现保留了显式结构推导、逐声明提升及重构，所得扩张还需要比较依赖的逻辑左规则、路径归纳及单价闭项。@kaposi-xie
