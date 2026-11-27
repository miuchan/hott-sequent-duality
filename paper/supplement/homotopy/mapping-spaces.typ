#import "notation.typ": *

= 内部迭代等同性与派生映射空间 <higher-identity-comparison>

记 $cal(Q)=cal(C)[W^(-1)]$ 为任一侧的无穷局部化，采用 @quasicategories 的模型。用 $overline(X)$ 和 $overline(f)$ 表示上下文与替换经局部化所得的对象与箭头。

== 依赖投影与局部化下的拉回 <display-pullbacks>

*命题。* 把与依赖望远镜投影同构的映射作为纤维化，两侧的上下文范畴与 @marking 的 $W$ 都成为 Brown 纤维范畴。局部化保持终对象，并把沿纤维化的普通拉回送到 $cal(Q)$ 中的同伦拉回。

*证明。* 记 $cal(P)$ 为上述纤维化类，$cal(A)$ 为对 $cal(P)$ 有左提升性质的映射类。空望远镜给出恒等纤维化，舍弃整个上下文给出到终对象的纤维化。固定基底时，复合两个依赖投影相当于拼接望远镜。对于与投影同构的映射，可先沿中间上下文的同构再索引后一段望远镜，再拼接，因此 $cal(P)$ 对复合封闭。给定 $u : X arrow B$ 和投影 $B . Theta arrow B$，其拉回为 $X . Theta[u] arrow X$。CwF 的上下文扩张泛性质逐声明建立此方块的拉回性质。由此得到 $cal(P)$ 的拉回稳定性。

Gambino 与 Garner 的引理 11 将任意 $f:X arrow Y$ 分解为
$ X arrow^(i_(f)) (x:X, y:Y, p:I_(Y)(f(x),y)) arrow^(q_(f)) Y, $
其中 $i_(f)(x) = (x,f(x),refl_(f(x)))$ 对每个单声明的依赖投影有左提升性质，$q_(f)$ 是忘掉 $x,p$ 的投影。该投影可将端点 $y$ 重排到最前面。对单声明投影逐个提升，再沿同构转移，等价于对 $cal(P)$ 提升。Gambino 与 Garner 的命题 14 还表明这个左类沿依赖投影拉回稳定。其语法假设是上下文的结构规则、等同性形成与反身规则，以及带依赖后缀参数的 $J$ 及其判断性反身计算。@path-telescope 用 $Pi$ 抽象给出了后一条规则，并用逐分量消去处理目标望远镜。在任意固定前缀下作同一归纳即可得到带基底版本。因而两个结果都适用于此处的判断等式商。由同构不变性，左类沿任何 $cal(P)$ 映射拉回稳定。@gambino-garner

为核对弱等价类，设 $p:E=B . Theta arrow B$ 为依赖投影。保持前缀 $B$ 不动，只对后缀 $Theta$ 作 @path-telescope 的归纳，得到相对路径对象
$ E arrow^(r^(B)_(E)) P^(B)_(E) arrow^((s^(B)_(E),t^(B)_(E))) E times_(B) E. $ <relative-path-object>
空后缀的起点取 $P^(B)_(B)=B$。每个新声明分别在两个后缀端点取值，再加入从运输后的第一个分量到第二个分量的等同性类型。把端点声明移到路径声明之前，端点对映射就是依赖投影。这个构造和相对 $J$ 沿基底再索引稳定，因为每步由扩张、相应类型规则和严格的再索引律给出。

反身映射 $r^(B)_(E)$ 属于 $cal(A)$。给定它对某一纤维化的提升问题，先将右侧纤维化沿方块下边拉回到 $P^(B)_(E)$。选定依赖投影的表示后，提升问题就是把 $E$ 上给定的对角截面扩张到 $P^(B)_(E)$。以 $B$ 为基底逐声明作相对 $J$ 得到该扩张，反身计算给出严格的复合等式。取 $B=1$ 时，这个相对路径对象就是 @path-telescope 的绝对路径对象。故 Kapulkin 与 Szumiło 定义 2.11 所用的路径与 @weak-equivalences 所用的路径一致，双侧同伦逆给出的弱等价正是 $W$。以上验证了族范畴的四条公理。由其定理 2.17，$(cal(C),cal(P),W)$ 是 Brown 纤维范畴。@kapulkin-szumilo

最后，普通神经 $N cal(C)$ 的映射空间是离散的，因此普通拉回和终对象满足相应的无穷范畴泛性质。$W$ 的二取三、纤维化及平凡纤维化的拉回稳定性、到终对象的纤维化以及弱等价后接纤维化的分解，分别来自上述 Brown 结构。这正是 Cisinski 定义 7.4.12 中全体对象都纤维的情形。由其命题 7.5.6，局部化保持终对象和沿纤维化的拉回。以 $u:X arrow B$ 为任意替换，$p:E arrow B$ 为纤维化，所得比较为
$ overline(X times_(B) E)
  tilde.eq overline(X) times_(overline(B)) overline(E) quad "于" quad cal(Q), $ <localized-pullback>
其中右边是无穷范畴的拉回。Rezk 构造同样实现对 $W$ 的局部化，因此该比较也在本文选定的模型中成立。$square$ @cisinski

== 路径空间的派生截面定理 <derived-sections>

#block(sticky: true)[令 $u:X arrow B$ 为替换，$p:E=B . Theta arrow B$ 为依赖投影。给定 $a,b:X arrow E$ 满足 $p a=p b=u$，记]
$ M = Map_(cal(Q)_(slash overline(B)))(overline(u),overline(p)). $
$overline(a),overline(b)$ 表示由严格交换三角形给出的 $M$ 中两点。

#block(sticky: true)[对依赖投影 $q:D arrow X$，定义其在 $X$ 上的派生截面空间]
$ Sec^(infinity)_(X)(D) =
  Map_(cal(Q)_(slash overline(X)))(id_(overline(X)),overline(q)). $
这里 $Map$ 为映射空间，$Path_(M)(v,w)$ 是空间 $M$ 中两点之间的路径空间，即对角线 $M arrow M times M$ 在 $(v,w)$ 上的同伦纤维。

*定理。* 令 $I_(E\/B)(a,b)$ 为沿 $(a,b):X arrow E times_(B) E$ 实例化的相对路径望远镜。设
$ D_(a,b)=X . I_(E\/B)(a,b)=X times_(E times_(B) E) P^(B)_(E). $
则有自然的空间等价
$ Sec^(infinity)_(X)(D_(a,b)) tilde.eq Path_(M)(overline(a),overline(b)). $ <identity-space>
该等价与再索引相容。取 $B=1$、$E=Gamma$ 时，$M$ 是两个上下文之间的映射空间。

*证明。* @localized-pullback 将 $E times_(B) E$ 送到切片 $cal(Q)_(slash overline(B))$ 中的乘积，并将定义 $D_(a,b)$ 的拉回送到该切片中的拉回。@relative-path-object 中的 $r^(B)_(E)$ 在局部化后为等价，而它与端点对的复合是对角线。因此在该切片内，$overline(P^(B)_(E)) arrow overline(E times_(B) E)$ 等价于 $overline(p)$ 的对角线。

在切片里对上述方块施加 $Map(overline(u),-)$。由映射空间的极限泛性质，结果是空间的同伦拉回。右下角为 $M times M$，左下角为 $Map(overline(u),overline(u))$，其恒等点送到 $(overline(a),overline(b))$。取这个恒等点上的同伦纤维，右侧给出 $Path_(M)(overline(a),overline(b))$。左侧给出从恒等三角形到 $overline(D_(a,b)) arrow overline(X)$ 的映射空间，也就是 $Sec^(infinity)_(X)(D_(a,b))$。这使用了切片的切片等价于直接在 $overline(X)$ 上取切片。若 $v:X' arrow X$，重索引 $D_(a,b)$ 得到 $D_(a v,b v)$。同一拉回计算把截面的再索引对应到路径在 $overline(v)$ 下的前复合。$square$

== 固定边界的逐阶迭代 <iterated-identity>

令 $D_(0) = X times_(B) E$，看作 $X$ 上的依赖扩张，并置 $M_(0)=M$。在第 $n$ 步，取 $D_(n) arrow X$ 的两个严格截面 $a_(n),b_(n)$，用它们在比较等价下的像 $tilde(a)_(n),tilde(b)_(n)$ 作端点，并定义
$ D_(n+1) &= X . I_(D_(n)\/X)(a_(n),b_(n))
     = X times_(D_(n) times_(X) D_(n)) P^(X)_(D_(n)), \
  M_(n+1) &= Path_(M_(n))(tilde(a)_(n),tilde(b)_(n)). $ <iterate-identity>

*定理（任意阶）。* 对任意有限的边界选择序列，上述递归有定义，且每一阶都有空间等价
$ M_(n) tilde.eq Sec^(infinity)_(X)(D_(n)). $ <all-degrees>

*证明。* 由 @localized-pullback 与切片的拉回泛性质，$M_(0) tilde.eq Sec^(infinity)_(X)(D_(0))$。若已在第 $n$ 阶得到等价，就在基底 $X$ 上对 $D_(n) arrow X$ 及其两个截面应用 @identity-space。所得拉回 $D_(n+1) arrow X$ 仍是依赖投影，所得空间由归纳假设识别为 $M_(n+1)$，故可继续归纳。$D_(n)$ 记录前面各次选定的边界。每次在 $X$ 上取相对路径，固定的正是这些边界。$square$

例如 $B=1$ 且目标上下文由一个闭类型 $A$ 构成。给定 $f,g:X arrow (z:A)$，$D_(1) arrow X$ 的截面是在 $X$ 中的 $p:Id_(A)(f,g)$。给定这样的 $p,q$，$D_(2) arrow X$ 的截面是在 $X$ 中的 $alpha:Id_(Id_(A)(f,g))(p,q)$。依次固定平行的内部路径后，$D_(n)$ 给出第 $n$ 阶迭代等同性。对多声明望远镜，每一阶用相对 $I$ 的逐分量规则计算。

*推论。* 对这样固定的边界，$pi_(0) M_(n)$ 可由 $D_(n) arrow X$ 的严格语法截面模相对望远镜同伦计算。取某个严格截面为基点，初始两端点都取该截面，此后都取上一阶的反身截面。这样 @iterate-identity 给出迭代循环空间的模型，也就给出各阶同伦群的元素表示。

为证此推论，在 $cal(C) slash X$ 中取以 $X$ 为底的纤维化所张成的满子范畴。它继承族范畴结构。终对象为 $id_(X)$，拉回和分解由底层得到。在分解中，中间对象到 $X$ 的映射是两个纤维化的复合。此子范畴的左类与底层左类相符。事实上，给定底层提升问题，沿其下边将右侧纤维化拉回到左箭头的余域。这个拉回投影的两端都纤维化于 $X$，故切片中的提升性质给出底层提升。反方向直接由底层提升得到，填充自动保持到 $X$ 的底映射。因而可以沿纤维化拉回左类。每个对象在该族范畴中都是余纤维的。由 Kapulkin 与 Szumiło 的引理 2.18 和 2.3，继承的弱等价恰好是相对路径对象下的同伦等价。@kapulkin-szumilo

Cisinski 定理 7.5.18 应用于切片，使上述纤维化子范畴的局部化等价于整个切片的局部化。再用推论 7.6.13，所得范畴等价于 $cal(Q)_(slash overline(X))$。在纤维化切片中，@ordinary-localization 的论证以相对反身映射及相对路径重做，说明其普通局部化就是严格替换模相对望远镜同伦。因此从 $id_(X)$ 到 $D_(n) arrow X$ 的同态集，正是上述截面商，也就是 $pi_(0) Sec^(infinity)_(X)(D_(n))$。在选定反身基点的情形，这给出 $pi_(n)(M)$ 的元素表示。$square$ @cisinski

以上等价的自然层次是带指定边界的空间。Rezk 模型中具体单形的代表依赖纤维替换。严格 CwF 同构保持各相对路径对象、反身映射以及定义 $D_(n)$ 的再索引，故两边的派生截面比较与 $F_(infinity),G_(infinity)$ 相容。
