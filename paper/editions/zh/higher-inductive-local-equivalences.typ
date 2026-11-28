#import "../../math/notation.typ": Fun

== 覆盖局部等价与 Čech 完备化 <hit-cover-local-repair>

固定一个立方预层基底的小范畴 $cal(C)$，必要时取较大的元理论宇宙，并给出经过检验的签名沿其箭头的相容严格重索引。选择包含恒等、对复合和在 $cal(C)$ 中的拉回封闭的单映射覆盖。可取其中给定了重索引的逐点满一致纤维化。采用一个筛含有选定覆盖时即为覆盖筛的 Grothendieck 拓扑。特别地，覆盖的每个 Čech 项都在该位点中。

令 $cal(L)(B)=cal(A)_B[W_B^(-1)]$ 为 @hit-cubical-derived-sections 的局部化代数预层。对 $B$ 上的严格映射 $f$，置
$
  W_B^(upright("loc")) =
  { f : "存在覆盖" v:T arrow B "使" v^*f in W_T }.
$

*定理。* 存在从 $cal(L)$ 到在这些覆盖上满足相容 Čech 下降的 $(infinity,1)$-范畴预层 $cal(L)^(upright("sh"))$ 的泛映射。在 $B$ 上的原严格映射中，恰好 $W_B^(upright("loc"))$ 中的映射在 $cal(L)^(upright("sh"))(B)$ 里成为等价。这是 Čech 下降对原映射所迫使的最小扩大。

*证明。* 取完备 Segal 空间呈现
$
  X_n(B)=Fun([n],cal(L)(B))^(upright("core")),
$
其中上标表示极大子类群胚。各层应用空间值层化 $a$。由 Lurie 命题 6.2.2.7 和推论 6.2.1.6，该位点的局部化是左正合的，故保留 Segal 拉回。检验完备性时取 $T_0=X_2 times_(X_1) X_0$，其中两映射分别是三角的长边和恒等边。两条短边给出从 $T_0$ 到 $X_1$ 的两映射。沿此取纤维积 $T arrow X_1$。其像为 $X_1$ 的等价边子对象 $E(X)$。两个三角在同伦范畴中分别见证左逆和右逆；反过来，逆与两条恒等式给出这样的三角。拉回记录选定的三角，取像只保留其存在性。空间预层中此计算为逐点计算。@lurie-higher-topos @rezk

层化保持像。左正合性保证保持单态射；保持有限极限和余极限又保证保持 Čech 实现，进而保持有效满射。故 $a E(X)$ 是 $T(a X) arrow a X_1$ 的层中像。由原完备性，退化映射将 $a X_0$ 与该像识别。因此在 Segal 空间 $a(X)(B)$ 中，该像的一点在第一层与一条恒等边相连，故为等价。反过来，逐点等价具有两个三角见证，因而落在该像中。这证明了每个 $B$ 处的完备性，逐层所得的层给出 $cal(L)^(upright("sh"))$。对于由逐层为层的完备 Segal 空间所呈现的任意目标预层，映射经此构造因子分解，这是单纯对象上逐层层化的伴随。此层条件等价于相容 Čech 下降，因为单映射覆盖的代表性 Čech 神经实现其生成的筛，而这些筛组成基。@lurie-higher-topos

对 $B$ 上的严格 $f$，令 $S_f$ 为满足 $u^*f in W_T$ 的 $u:T arrow B$ 组成的筛。由 @hit-cubical-derived-sections 中的饱和性，这正是沿 $f$ 所决定的 $h_B$ 上的 $X_1$ 点拉回 $E(X) arrow X_1$。层化保持该拉回。$f$ 的像在 $cal(L)^(upright("sh"))(B)$ 中为等价，当且仅当子层 $a S_f arrow a h_B$ 为同构。其箭头点经等价子对象因子分解即给出该单态射的截面。由 Lurie 引理 6.2.2.16，这恰好要求 $S_f$ 为覆盖筛，即含选定覆盖。$cal(L)$ 的每个 Čech 下降解释都反演这些原映射，因为 Čech 极限中的等价可在各局部范畴检测。$cal(L)^(upright("sh"))$ 本身恰好反演这些原映射，故得最小性。$square$ @lurie-higher-topos

若位点包含 @hit-algebra-cech-obstruction 的非分裂覆盖，则 $q$ 属于 $W_B^(upright("loc"))$ 且在 $W_B$ 之外。因此相容下降迫使原类改变。逐点局部化 $cal(A)_B[(W_B^(upright("loc")))^(-1)]$ 映到 $cal(L)^(upright("sh"))(B)$。叠的构造还粘合局部对象、箭头及高阶相容性，故仅逐点反演不足以推出 Čech 定理。若关于基底自然的相对解释在 @hit-coherent-cech-descent 的拓扑斯语义中将选定覆盖送到有效满射并保持其 Čech 图表，其经 $cal(L)^(upright("sh"))$ 的因子分解由同一泛性质给出。
