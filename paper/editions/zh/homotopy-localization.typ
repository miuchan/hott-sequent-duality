#import "../../math/notation.typ": *
#import "../../math/formulas.typ": sectionEquivalence, sectionPullback

= 无穷局部化与固定边界的路径空间 <homotopy-localization>

严格语法同构保持等同性的规则。要看出它在局部化后保持哪些同伦信息，先在语法中构造替换之间的路径，再说明一个迭代等同性望远镜怎样计算固定端点的路径空间。

== 从单个类型的路径到上下文路径

在任一侧的上下文范畴 $cal(C)$ 中，态射是模判断等式的替换。对上下文 $Gamma$，递归构造路径上下文 $P_(Gamma)$、端点 $s,t:P_(Gamma) arrow Gamma$ 和反身映射 $r_(Gamma):Gamma arrow P_(Gamma)$，使 $s r_(Gamma)=t r_(Gamma)=Idmap$。同时构造望远镜消去子 $J_(Gamma)$。给定 $P_(Gamma)$ 上的类型 $C$ 和沿 $r_(Gamma)$ 的对角分支 $d:C[r_(Gamma)]$，消去所得项沿 $r_(Gamma)$ 限制后判断地等于 $d$。

空上下文的路径上下文本身也是空的，消去直接返回给定的项。若动机含依赖的参数后缀，先用迭代 $Pi$ 抽象后缀，通过 $J_(Gamma)$ 消去，再应用到后缀的通用变量。反身计算由 $J_(Gamma)$ 的计算与 $Pi beta$ 得到。消去也可以逐分量产生一个望远镜的截面，前一分量的反身计算保证后一分量的分支类型正确。

设 $A$ 是 $Gamma$ 上的类型。用 $J_(Gamma)$ 消去到 $Pi_(a:A[s]) A[t]$，对角分支取恒等函数，就得到沿 $p:P_(Gamma)$ 的运输 $tr_(A)(p,a)$。扩张后的路径上下文是
$
  P_(Gamma . A) = (p:P_(Gamma), a:A[s], b:A[t],
                             e:Id_(A[t])(tr_(A)(p,a),b)).
$
两端为 $(s(p),a)$ 与 $(t(p),b)$，在 $(x,a)$ 上的反身元组为 $(r_(Gamma)(x),a,a,refl_(a))$。要构造扩张后的 $J$，先把动机限制到 $p=r_(Gamma)(x)$。此时末三个声明化为 $a,b:A(x)$ 及 $e:Id_(A(x))(a,b)$。先对 $e$ 应用通常的 $J$，再用带 $a,b,e$ 参数的 $J_(Gamma)$ 推广到一般的 $p$。两次反身计算依次恢复给定的对角分支。@gambino-garner @kapulkin-lumsdaine

每个端点声明只依赖同一端点之前的分量，因此可以把全部端点移到路径声明之前，得到 $P_(Gamma)≅(x:Gamma,y:Gamma,I_(Gamma)(x,y))$。后缀 $I_(Gamma)(x,y)$ 称为路径望远镜。例如对 $Gamma=(U_0:cal(U),x:El(U_0))$，从 $(U_0,x)$ 到 $(V_0,y)$ 的路径先给出 $p:Id_(cal(U))(U_0,V_0)$，再给出 $e:Id_(El(V_0))(tr_(El)(p,x),y)$。运输确保第二个等同性的两端同属 $El(V_0)$。

== 哪些替换被反演

两个替换 $f,g:X arrow Gamma$ 同伦，指存在 $H:X arrow P_(Gamma)$ 使 $s H=f$ 且 $t H=g$。等价地，其路径分量给出 $I_(Gamma)(f,g)$ 的截面。反身映射给出常路径。向端点颠倒的望远镜作路径归纳得到逆路径。复合时把第三端点及第二条路径作为参数，对角分支取第二条路径。前复合是代入，后复合可向像端点之间的路径望远镜作归纳，对角分支取像的反身元组。因此，同伦与替换复合相容。

用 $W$ 表示有双侧同伦逆的替换类，也就是同伦商中同构的原像。反身映射 $r_(Gamma)$ 在 $W$ 中，其同伦逆可取 $s$。一侧等式直接成立，另一侧 $r_(Gamma)s∼_(h)Idmap$ 由沿反身分支向 $I_(P_(Gamma))(r_(Gamma)s,Idmap)$ 作归纳得到。反演 $W$ 的普通函子把 $s,t$ 都送到反身映射像的逆，因而也把 $s H,t H$ 送到同一映射。商函子本身反演 $W$，故同伦商满足普通局部化的泛性质。

== 局部化后的映射空间

记 $cal(Q)=cal(C)[W^(-1)]$ 为 $(infinity,1)$-局部化，用上划线表示在其中的对象和箭头。Rezk 分类图的 $(m,n)$ 单形是交换矩形 $[m] times [n] arrow cal(C)$，其纵向箭头都在 $W$ 中。将此图函子式地替换为完全 Segal 空间 $R$。由 Joyal–Tierney 定理 4.11，第一行 $R_(dot,0)$ 给出拟范畴。由 Mazel–Gee 定理 3.8，插入纵向恒等再作替换得到的 $N cal(C) arrow R_(dot,0)$ 实现对 $W$ 的局部化。取普通范畴为目标时，这个泛性质给出上面的同伦商。@rezk @mazel-gee @joyal-tierney

@eq-cwf 的严格同构及其逆保持构造路径望远镜所用的扩张、再索引、$Pi$ 和 $Id$ 的规则，故保持并反映 $W$。二者逐分量作用于分类图的矩形，依然严格互逆。取共同的函子式替换后，完全 Segal 空间的端点映射在对应端点上的纤维仍然同构。由 Reedy 纤维性，这些纤维计算整个派生映射空间，包括它的高阶同伦。

== 局部化保持沿依赖投影的拉回 <localized-display-pullbacks>

*命题。* 局部化保持终上下文，并把沿依赖望远镜投影的普通拉回送到 $cal(Q)$ 中的拉回。

*证明。* 把与依赖望远镜投影在底上同构的映射取为纤维化，把对纤维化有左提升性的映射组成的类称为左类。纤维化的复合由拼接望远镜给出，每个上下文到空上下文的映射都是纤维化。沿 $u:X arrow B$ 拉回 $B . Theta arrow B$ 得 $X . Theta[u] arrow X$，这是逐次应用上下文扩张的泛性质。类似地，左提升性只需对单声明的投影检验，再逐声明求提升。

由 Gambino–Garner 引理 11，$f:X arrow Y$ 分解为反身插入 $x mapsto (x,f(x),refl_(f(x)))$，再从 $(x:X,y:Y,p:I_(Y)(f(x),y))$ 投影到 $Y$。前段的左提升由带参数的望远镜消去给出，后段把声明 $y$ 重排到最前面后即为投影。左类还沿纤维化拉回稳定。设 $i:Y arrow B$ 在左类，将它沿 $B . A arrow B$ 拉回得到 $i^+:Y . A[i] arrow B . A$。对 $i^+$ 的单声明提升问题等价于把 $C$ 的一个项从 $Y . A[i]$ 延拓到 $B . A$。先沿 $A[i]$ 抽象给定项，再对 $i$ 用左提升延拓 $(Pi_(a:A) C)[i]$ 的项，最后应用到通用变量 $a$。$Pi beta$ 保证限制后得到原项。逐声明重复便得到沿整个望远镜的稳定性。@gambino-garner

若 $E=B . Theta$，固定前缀 $B$，只对后缀作路径构造，得到 $E arrow P^(B)_(E) arrow E times_(B) E$。重排端点后，后段是依赖投影。前段是反身映射 $r^(B)_(E)$，其对纤维化的提升问题，是把目标望远镜的对角截面延拓到相对路径对象上，由相对 $J$ 逐分量解决。取 $B=1$ 得到用来定义 $W$ 的绝对路径对象。以上是 Kapulkin–Szumiło 所用族范畴的公理，其定理 2.17 给出以 $W$ 为弱等价的 Brown 纤维范畴。弱等价满足二取三，平凡纤维化在拉回下稳定，任意映射可分解为弱等价后接纤维化。@kapulkin-szumilo

普通神经的映射空间离散，因此上述拉回和终对象在神经中仍满足相应的无穷范畴泛性质。Brown 公理于是给出 Cisinski 定义 7.4.12 所需的全体对象纤维情形。由其命题 7.5.6，沿纤维化的普通拉回局部化后仍是拉回，终对象也被保持。$square$ @cisinski

== 固定边界的派生截面定理 <derived-section-theorem>

令 $p:E arrow B$ 为依赖投影，$a,b:X arrow E$ 满足 $p a=p b=u:X arrow B$。这两个严格交换三角形给出 $M=Map_(cal(Q)_(slash overline(B)))(overline(u),overline(p))$ 中的两点。对投影 $q:D arrow X$，派生截面空间 $Sect^(infinity)_(X)(D)$ 指切片 $cal(Q)_(slash overline(X))$ 中从 $Idmap_(overline(X))$ 到 $overline(q)$ 的映射空间。

*定理。* 将相对路径望远镜沿 $(a,b)$ 实例化，得到 $D_(a,b)=X . I_(E\/B)(a,b)$。有下列与 $X$ 上的再索引相容的空间等价。
#sectionEquivalence

构造 $D_(a,b)$ 的方块在语法中是一个严格拉回。
#sectionPullback

*证明。* @localized-display-pullbacks 表明 $overline(E times_(B) E)$ 是 $overline(p)$ 在切片中的自乘积。相对反身映射局部化后为等价，与端点对的复合为对角线，因而相对路径对象给出同一条对角线的等价表示。沿 $(a,b)$ 拉回端点投影所得的方块，也由 @localized-display-pullbacks 成为切片中的拉回。

在该切片施加 $Map(overline(u),-)$。所得方块的底边从 $Map(overline(u),overline(u))$ 到 $M times M$，把恒等点送到 $(overline(a),overline(b))$。取这个恒等点上的同伦纤维，右边是 $M arrow M times M$ 在 $(overline(a),overline(b))$ 的纤维，也就是二者之间的路径空间。左边是在 $overline(u)$ 上的切片中求截面，两次取切片等价于直接在 $overline(X)$ 上取切片，故得到派生截面空间。沿 $v:X' arrow X$ 代入把 $I_(E\/B)(a,b)$ 送到 $I_(E\/B)(a v,b v)$，在路径空间侧则是沿 $overline(v)$ 前复合。$square$

== 逐阶迭代

置 $D_0=X times_(B) E$、$M_0=M$。拉回泛性质给出 $Sect^(infinity)_(X)(D_0)≃M_0$。在第 $n$ 阶选 $D_n arrow X$ 的两个严格截面 $a_n,b_n$，记其在 $M_n$ 中的像为 $tilde(a)_n,tilde(b)_n$。置
$
  D_(n+1) &= X . I_(D_n\/X)(a_n,b_n),   M_(n+1) &= Path_(M_n)(tilde(a)_n,tilde(b)_n).
$
对 $D_n arrow X$ 和底映射 $Idmap_(X)$ 应用 @derived-section-theorem，得到 $Sect^(infinity)_(X)(D_(n+1))≃M_(n+1)$。由于 $D_(n+1) arrow X$ 仍是依赖投影，这一步可继续迭代。每次都在已记录前面边界的望远镜中取相对路径，故所有较低阶的边界继续固定。

例如取 $B=1$ 且目标上下文只有一个闭类型 $A$。第零阶的截面是 $X$ 中的 $A$ 项。固定两个这样的项 $f,g$ 后，第一阶截面是 $p:Id_(A)(f,g)$。再固定其中的 $p,q$，第二阶截面是 $alpha:Id_(Id_(A)(f,g))(p,q)$。这些判断始终在 $X$ 中。定理识别的是各阶的空间。

要计算连通分支，取 $X$ 上的切片中以纤维化为对象的满子范畴。它继承纤维范畴结构。分解留在 $X$ 上，因为中间对象到 $X$ 是两个纤维化的复合。任一平凡纤维化有截面，而且该截面自动在 $X$ 上。由 Kapulkin–Szumiło 引理 2.18 和 2.3，继承的弱等价恰是相对路径对象意义下的同伦等价。Cisinski 定理 7.5.18 和推论 7.6.13 将这个纤维化切片的局部化识别为 $cal(Q)_(slash overline(X))$。因此普通局部化的同伦商论证表明，$pi_0 M_n$ 由 $D_n arrow X$ 的严格截面模相对同伦计算。取同一严格截面为两端，随后各次都取反身截面，即得到基于该点的同伦群元素表示。若端点只在派生空间中给出，须先选严格代表并沿连接路径转移边界。路径构造、代入及逐阶比较都由严格语法同构保持。@kapulkin-szumilo @cisinski
