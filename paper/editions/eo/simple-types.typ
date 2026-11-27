#import "../../math/notation.typ": *

= La simplatipa bazo kaj la GMZ-izomorfio <simple-types>

Fiksu aron de atomaj tipoj kaj formu tipojn per la sago $A arrow B$. Kuntekstoj estas finiaj listoj de distingitaj variabloj kun tiuj tipoj. En la $lambda$-sintakso la konstruoj estas variablo, abstraktado kaj aplikado, kun la tipitaj $alpha$, $beta$, $eta$ kaj kongrueco. Anstataŭigo estas samtempa opolo. En la sekventa sintakso aldonu la strukturajn operaciojn en la sekva alineo, la dekstran regulon por abstraktado kaj la maldekstran regulon por uzado de funkcia hipotezo.

Estas identecaj kaj komponitaj strukturaj sagoj, kaj unika sago al la malplena kunteksto. La etendo $Gamma . A$ havas projekcion $pi_(A)$ kaj lastan variablon $q_(A)$. Por $t:A$ en $Gamma$ estas sekcio $s_(t):Gamma arrow Gamma . A$, kaj por $rho:Delta arrow Gamma$ estas levo $rho^(+A):Delta . A arrow Gamma . A$. Reindeksado de pruvo estas sintaksa nodo $X[rho]$. Ĝiaj identeca kaj kompona leĝoj akompanas la kategoriajn leĝojn. La leĝoj por etendo estas
$
  pi_(A) compose s_(t) &∼ Idmap, & q_(A)[s_(t)] &∼ t, \
  pi_(A) compose rho^(+A) &∼ rho compose pi_(A), & q_(A)[rho^(+A)] &∼ q_(A), \
  sigma &∼ (pi_(A) compose sigma)^(+A) compose s_(q_(A)[sigma]).
$
La lasta leĝo validas kiam la celkunteksto de $sigma$ estas $Gamma . A$. La kunteksto indikas la ĝustan projekcion aŭ lastan variablon. Tiel $⟨rho,t⟩=rho^(+A) compose s_(t)$ estas unike determinita de siaj du komponantoj. Malfortigo forgesas, interŝanĝo permutas kaj kuntiro ripetas koncernajn komponantojn. La nodo $X[s_(t)]$ estas unuvariabla tranĉo.

El $Gamma . A ⊢ b:B$ oni formas la dekstran pruvon $lambda b$. Por $a:A$ en $Gamma$ oni formas la maldekstran kapon $Gamma.(A arrow B) ⊢ H_(a):B$. La ĉefa hipotezo estas la lasta funkcia variablo. La ĝenerala apliko estas $E(f,a)=H_(a)[s_(f)]$. La maldekstra regulo kun daŭriga pruvo $k$ ekspansias al $k[s_(H_(a))]$. Reindeksado trairas la dekstran regulon uzante $rho^(+A)$ kaj kontentigas $H_(a)[rho^(+(A arrow B))]∼H_(a[rho])$. Oni povas generi ambaŭ interŝanĝojn nur ĉe projekcioj, sekcioj kaj iliaj levoj. La rekonstruo malkomponas ĉiun sagon laŭ la longo de sia celkunteksto. Aldonu la ĉeftranĉon kaj la regulon de funkcia ekspansio
$
  H_(a)[s_(lambda b)]∼b[s_(a)],
  quad
  lambda E(f[pi_(A)],q_(A))∼ f.
$

En ĉeftranĉo oni plenigas la hipotezon uzatan de la maldekstra regulo per pruvo konstruita de la responda dekstra regulo. Ekzemple, en kunteksto $a:A$ kun freŝa hipotezo $f:A arrow A$, la maldekstra kapo aplikas $f$ al $a$. Se oni tranĉas la identecon $lambda x . x$ en la lokon de $f$, la unua ekvacio donas $a$. La dua ekvacio reakiras funkcion per malfortigo, apliko al freŝa variablo kaj posta abstraktado.

La traduko $F$ legas strukturajn sagojn kiel opolojn kaj plenumas la reindeksadojn. Ĝi sendas $H_(a)$ al $app(q,a[pi])$ kaj sekve $E(f,a)$ al $app(F(f),F(a))$. La ĉeftranĉo kaj la ekspansio fariĝas $beta$ kaj $eta$. La inversa traduko $G$ legas variablon per projekcioj, rekonstruas opolon per parigo kaj legas aplikon per $E$. Komparante la du komponantojn de $s_(f) compose rho$ kaj $rho^(+(A arrow B)) compose s_(f[rho])$, oni ricevas
$
  E(f,a)[rho]∼E(f[rho],a[rho]).
$
Tio, la regulo por abstraktado kaj la komponantaj leĝoj pruvas per indukto, ke $G$ konservas anstataŭigon kaj la termegalecojn. La inverso ĉe la maldekstra kapo estas
$
  G F(H_(a))∼H_(a[pi])[s_(q)]
  ∼H_(a)[pi^(+(A arrow B))][s_(q)]∼H_(a),
$
ĉar $pi^(+(A arrow B)) compose s_(q)=⟨pi,q⟩=Idmap$ en la kvociento. La daŭrigo unue ekspansias. Ĉe struktura sago oni komparas la komponantojn, kaj la aliaj kazoj sekvas el la konstruoj. Tial $F$ kaj $G$ estas striktaj inversoj.

== Fiksaj parametroj kaj la originala pruvokategorio

Fiksu $Gamma$ kaj konsideru la plenan subkategorion de la tranĉaĵo $cal(C) slash Gamma$ sur $Idmap_(Gamma)$ kaj la sagoj $pi_(A):Gamma . A arrow Gamma$. Jen la formala fina objekto $bold(1)$ kaj la objektoj $A$. Por $Delta$ egala al $Gamma$ aŭ $Gamma . A$, nomu ĝian bazan sagon $p_(Delta)$. La sagoj el $p_(Delta)$ al $pi_(B)$ estas precize $⟨p_(Delta),b⟩$, kun $b:B$ en $Delta$. La inverso prenas $q_(B)[rho]$. La lasta komponanto de komponaĵo estas $v[rho]$, kaj tiu de identeca sago estas la lasta variablo.

En la termokategorio la sago el $A$ al $B$ povas tial esti skribita kiel $Gamma ⊢ lambda x.b:A arrow B$. Malabstraktado estas apliko al la malfortigita lasta variablo. La leĝoj $beta$ kaj $eta$ faras ilin inversaj. Sago el $bold(1)$ al $B$ estas termo de $B$ en $Gamma$. En sinsekvo $A arrow B arrow C$ la komponaĵo estas $lambda x . N(M x)$. Kun fonto $bold(1)$ kaj meza formulo ĝi estas $N M$. Kun formulo kiel fonto kaj $bold(1)$ kiel meza objekto ĝi estas la konstanta abstraktaĵo $lambda x . N$, kaj kun ambaŭ egalaj al $bold(1)$ ĝi estas $N$. Ĉiu sago al $bold(1)$ estas unika. Tiuj estas la leĝoj de Difinoj 3.1 kaj 3.7 de Murfet–Troiani. Ilia Lemo 3.6 identigas la klasojn limigitajn per $Q=[Gamma]$ kun klasoj havantaj reprezentanton kies liberaj variabloj estas en $Gamma$. La samaj $beta eta$-klasoj estas kalkulataj en la fiksa kunteksto, ĉar redukti al komuna normformo konservas la tipon kaj la limigon de liberaj variabloj. #cite(<gmz>)

Por identigi ankaŭ la originalan pruvokategorion, prenu $Gamma$ sen ripetoj de la sama tipita variablo. La sama formulo rajtas etikedi plurajn distingitajn variablojn. Sekvu la devenon de hipotezpozicioj en la antaŭpruvo de Murfet–Troiani. Aksiomo legiĝas kiel la variablo de la koncerna pozicio. Malfortigo, permuto kaj kuntiro reindeksas tiujn poziciojn, la lasta per ripeto de unu variablo. Tranĉo de pruvo $a:A$ en antaŭpruvon $k$ anstataŭigas la koncernan pozicion de $k$ per $a$ jam malfortigita al la konkluda kunteksto. La dekstra enkonduko metas la forigotan hipotezon laste kaj abstraktas. Por maldekstra apliko kun funkcia hipotezo $y:A arrow B$, unue formu $E(y,a)$ en la konkluda kunteksto kaj poste reindeksu la daŭrigon per tiu komponanto kaj la konservitaj pozicioj.

Indukto sur la originala antaŭpruvo montras, ke ĝia legaĵo, sekvata de $F$, donas la originan termetikedon. La du esencaj paŝoj estas ordinara tranĉo $k[x ↦ a]$ kaj maldekstra implico $k[x ↦ y a]$. La bone etikeditaj antaŭpruvoj apartigas la forigotajn poziciojn, kaj la restantaj renomoj estas $alpha$-egalecoj. Propozicio 4.16 de Murfet–Troiani kaj la reflektado de egaleco per $F$ garantias, ke la legado estas difinita sur la pruvokvociento. La artikola malabstraktado $pi(x)$ havas termon $M x$. La posta tranĉo kaj kunigo de la du kopioj de $Gamma$ tial donas, post dekstra enkonduko, ĝuste $lambda x . N(M x)$. En la tri kazoj kun $bold(1)$ ĝi donas la ĵus listigitajn komponojn. La aksioma identeco donas $lambda x.x$.

Tial la kompozicio de la originala legado, nia strikta simplatipa izomorfio kaj la ĵusa komparo per abstraktado kaj aplikado estas la tradukofunktoro de ilia Teoremo 4.15. Ĉar ĝi kaj la du lastaj faktoroj estas izomorfioj, ankaŭ la legado estas izomorfio. Reprezentanton de la inverso oni povas konstrui el termo, legante variablon kiel aksiomon kaj abstraktaĵon dekstre. Por apliko $N M$, formu $y:A arrow B,x:A ⊢ B$ per maldekstra implico kaj du aksiomoj, tranĉu $N$ kaj $M$ en ties du poziciojn, kaj kuntiru la du parametro-listojn. La rezulta termetikedo estas $N M$ per indukto. La originala Propozicio 4.16 permesas ĉi tiun elekton sur klasoj. Ilia Teoremo 4.49 liveras la respondajn originalajn normformojn. #cite(<gmz>)
