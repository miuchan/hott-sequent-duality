#import "../../math/notation.typ": *
#import "../../math/formulas.typ": sphereTower

= Pli altaj induktaj tipoj <higher-inductive-types>

Ankaŭ ĉe pli alta indukta tipo la ĉefa termo elektas la fibron de la motivo en kiu finiĝas la elimino. Juĝa komputo ĉe punkto fariĝas ĉeftranĉo. Propozicia komputo ĉe vojo estas atestata per termo de identectipo. En la cirkla ekzemplo la punkta komputo ĝustigas ambaŭ finojn de la vojo-atesto.

== Cirklo kaj ĝenerala etendoteoremo

Por familio $C$ sur $A$, kaj $r:Id_(A)(x,y)$, metu
$
  DPath_(C)(r;a,b)=Id_(C[s_(y)])(tr_(C)(r,a),b).
$
Por sekcio $h$ de $C$, ĝia dependa ago $apd_(h)(r)$ havas ĉi tiun tipon kun finitermoj $h[s_(x)],h[s_(y)]$. Transporto kaj dependa ago estas difinitaj per $J$, kun identeca transporto kaj reflekso en la diagonalaj branĉoj.

Aldonu la fermitan tipon $S^(1)$, bazpunkton $base:S^(1)$ kaj buklon $loop:Id_(S^(1))(base,base)$. Elimindatumoj $D$ konsistas el motivo $C$ en $Gamma . S^(1)$, termo $b:C[s_(base)]$ kaj $l:DPath_(C)(loop;b,b)$. La elimino $ind_(D)(u):C[s_(u)]$ komputas juĝe en la bazpunkto al $b$. Por la buklo la regulo donas termon de identectipo,
$
  beta_(loop)(D)
    : Id_(DPath_(C)(loop;b,b))(apd_(h_(D))(loop),l),
  quad h_(D)=ind_(D[pi])(q).
$
La punkta komputo igas la du finojn de la dependa ago juĝe egalaj al $b$. La Book-HoTT reguloj tiel donas juĝan punkto-komputon kaj pruvtermon por la vojo-komputo. @hott-book

En la sekventa flanko formu $H_(D):C$ en $Gamma . S^(1)$, difinu $E_(D)(u)=H_(D)[s_(u)]$ kaj donu la ĉeftranĉon $H_(D)[s_(base)]∼b$. Aldonu la buklan kalkulateston kun $h_(D)$ anstataŭigita per $H_(D)$. La ĉeftranĉo garantias ĝian tipon. Oni aldonas la interŝanĝon de la kapo kun levita struktura paŝo, kaj la reindeksan leĝon de la bukla atesto kun la samaj datumoj reindeksitaj. La motivo vojaĝas kun la levo kaj la branĉoj laŭ la baza sago.

La argumento ĝeneraliĝas al reguloj kun unu ĉefa termo. Por motivo $R_(D)$ en $Gamma . P_(D)$ kaj termoflanka elimino $E^(T)_(D)(u):R_(D)[s_(u)]$, aldonu la koncernajn formadojn kaj enkondukojn sendepende, la sekventan kapon $H_(D):R_(D)$ kaj la tranĉojn sur la punktaj konstruoj. La tipkontrolo de nova vojo-atesto uzas la jam listigitajn punktajn komputojn. Se atesto situas en etendo per teleskopo $Theta_(D)$, ĝia interŝanĝo reindeksas per la levo tra tiu teleskopo. Tipu la interŝanĝojn ĉe la bazaj strukturaj paŝoj; komponado etendas ilin al ajna struktura sago.

*Pruvo de la etendo.* La rilato $s_(u) compose rho∼rho^(+P_(D)) compose s_(u[rho])$ pruvas la reindeksadon de $E_(D)(u)$. Tio etendas la anstataŭigan indukton al la nova termokonstruo. $F(H_(D))=E^(T)_(F(D)[pi])(q)$ kaj $G(E^(T)_(D)(u))=H_(G(D))[s_(G(u))]$ konservas la punkto-komputojn. La tipoj de atestoj uzas la pli fruajn formadajn kaj komputajn leĝojn, do la atestoj mem estas tradukataj kiel la samspecaj konstruitaj termoj. Ĉe la kapo la antaŭa rondiro uzas $pi^(+P_(D)) compose s_(q)=Idmap$, ĉe daŭrigo la loka ekspansio. La aliaj novaj nodoj sekvas per kongrueco. Sekve ambaŭ etenditaj tradukoj restas striktaj inversoj, kaj la sekventaj egalecoj koincidas precize kun la respondaj termegalecoj. La cirklo plenumas la hipotezojn, kun motivo $C$ kaj la ĵus kontrolita bukla atesto. $square$

La rezulto por la cirklo estas esprimebla ĉe la ĉirkaŭa tipnivelo. Se la elekto estas malgranda cirklo, oni povas aldoni en ambaŭ sintaksoj fermitan kodon kaj unu juĝan malkodan leĝon. La aldonaĵo kongruas kun la sama rondiro.

== Detekti la buklon per unuvalenteco

Por konstanta familio kun valoro $A$, $J$ donas vojon $c(r,a):tr_(A)(r,a)=a$. Por $a:A$ kaj $p:Id_(A)(a,a)$, la konstanta motivo de cirklindukto kun datumoj $a$ kaj $c(loop,a) dot p$ difinas $h:S^(1) arrow A$. La dependa ago estas homotopia al $c(r,h(x)) dot ap_(h)(r)$ per $J$ sur $r$, elektante juĝan maldekstran unuon por vojkunmeto. La bukla kalkulatesto kaj nuligo de la komuna maldekstra faktoro do donas $ap_(h)(loop)=p$.

Nun prenu $u:cal(U)$ kaj $e:Equiv(El(u),El(u))$. La aksioma unuvalenteco donas fibrecentron $(p,epsilon)$ kun $p:Id_(cal(U))(u,u)$ kaj $epsilon:upright("idtoeq")(p)=e$. Uzu la ĵusan rikuran mapon kun datumoj $u,p$. Se $loop=refl_(base)$, ĝia ago al egaleco kune kun la bukla kalkulatesto donas $p=refl_(u)$, kaj per $upright("idtoeq")$ rezultas, ke $e$ egalas la identecan ekvivalenton. Tia detektilo estas interna kondiĉa aserto en la elektita fragmento. En modelo kun malgranda tipo havanta neidentecan memekvivalenton, ĝi atestas, ke la generanta buklo ne estas homotopia al reflekso. @hott-book

== Finiaj grafoj kaj parametrohava kunpuŝo

Por ekstera finia direkta grafo $(V,J,s,t)$ aldonu tipon $X$, punktojn $v_(i)$ kaj vojojn $e_(j):Id_(X)(v_(s(j)),v_(t(j)))$. La motivo $C$ havas branĉon $d_(i):C[s_(v_(i))]$ por ĉiu vertico, kaj $l_(j):DPath_(C)(e_(j);d_(s(j)),d_(t(j)))$ por ĉiu eĝo. Donu ĉeftranĉon sur ĉiu vertico, kaj ateston de identectipo por la egalaĵo inter la dependa ago sur $e_(j)$ kaj $l_(j)$. La punkto-komputoj kontrolas la du finojn de ĉi tiu tipo, kaj la reindeksa regulo konservas ilin parametro post parametro. La supra etendoteoremo do validas. Unu vertico kun unu buklo donas la cirklon kiel instancon de la signaturo. Du verticoj kun unu eĝo donas la intervalon, kaj unu vertico kun finie multaj bukloj donas la signaturon de ilia kojna sumo. Tipa priskribo de tiaj homotopiaj koegaligiloj aperas en §6.12 de la HoTT-libro. @hott-book

Por homotopia kunpuŝo fiksu en $Gamma$ tipojn $S,A,B$ kaj la mapojn $f:S arrow A$, $g:S arrow B$ super $Gamma$. Kun ĉefaj datumoj $L=(S,A,B,f,g)$ formu $P$, kaj skribu ĝiajn konstruilojn $upright("inl")(a)$, $upright("inr")(b)$ kaj $gamma(c):Id_(P)(upright("inl")(f(c)),upright("inr")(g(c)))$. La punktoj difinas anstataŭigojn
$
  i_(A):Gamma . A arrow Gamma . P, quad i_(B):Gamma . B arrow Gamma . P
$
super $Gamma$. La ekstremaj anstataŭigoj $l,r:Gamma . S arrow Gamma . P$ estas iliaj komponoj kun $f,g$. Por motivo $C$ en $Gamma . P$, prenu $d_(A):C[i_(A)]$ kaj $d_(B):C[i_(B)]$ en la respektivaj deklaraj etendoj. En $Gamma . S$ prenu branĉon
$
  d_(S):Id_(C[r])(tr_(C)(gamma,d_(A)[f]),d_(B)[g]).
$
La du punktaj komputoj estas $ind_(D)(upright("inl")(a)) equiv d_(A)[s_(a)]$ kaj $ind_(D)(upright("inr")(b)) equiv d_(B)[s_(b)]$. La voja atesto komparas la dependan agon de la ĝenerala sekcio sur $gamma$ kun $d_(S)$, en $Gamma . S$. Ĝia anstataŭigo per $s_(c)$ donas la ateston sur ĉiu $gamma(c)$. @hott-book

En la sekventa flanko donu la du respondajn ĉeftranĉojn kaj la vojan ateston por $H_(D)$. Por tipi ĝin ĉe la maldekstra fino, malkomponu $i_(A)$ en levitan projekcion kaj sekcion kun la maldekstra punktokonstruo. La interŝanĝo de $H_(D)$ kun la levo kaj la koncerna ĉeftranĉo donas $d_(A)[pi_(A)^(+A)][s_(q_(A))]∼d_(A)$. Poste reindeksu per $f$. La alia fino uzas $i_(B),g$. Por $rho:Delta arrow Gamma$ la du ordigoj de etendo kaj reindeksado komutas komponante, ekzemple
$
  rho^(+P) compose i_(A)' ∼ i_(A) compose rho^(+A)
$
por la rekonstruita $i_(A)'$. La mapoj el $Gamma . S$ kondutas analoge. La motivo vojaĝas laŭ $P$, la branĉoj laŭ $A,B,S$, kaj la transporto kaj dependa ago havas la reindeksadon de sia difino per $J$. Tial la atesto interŝanĝiĝas kun $rho^(+S)$ kaj la regulo plenumas la etendokondiĉojn.

== Sferoj en ĉiu finia pozitiva dimensio

Por bazita $A,a$ metu $Omega_(0)=A$ kaj $r_(0)=a$. Por familio $C$ kun elektita $b$ ĉe $a$, metu $K_(0)=C$ kaj $b_(0)=b$. La du turoj estas la jenaj.

#sphereTower

La unua familio $K_(1)(p)$ estas la tipo de dependaj vojoj de $b$ al si mem super la buklo $p$. Ĉe la sekva nivelo la bazpunkto estas $r_(1)=refl_(a)$ kaj la transportata termo $b_(1)=refl_(b)$ mem estas vojo.

La dua reflekso estas konvertita per la reflekso-komputo de transporto. Se $h:C$ estas sekcio kun $h(a) equiv b$, metu $h_(0)=h$ kaj $h_(k+1)(p)=apd_(h_(k))(p)$. La finoj de la ago konvertiĝas per $h_(k)(r_(k)) equiv b_(k)$, kaj sur reflekso oni ricevas $b_(k+1)$ juĝe. Tio samtempe pruvas la tipon kaj la bazpunktan komputon de ĉiuj novaj sekcioj. La turo reindeksiĝas strikte, ĉar ĝiaj ĉiuj paŝoj konsistas el identectipo, reflekso, transporto per $J$ kaj strukturaj operacioj.

Por ĉiu fiksa $n>0$, aldonu $S^(n)$, bazpunkton kaj generilon $omega_(n):Omega_(n)(S^(n),base)$. La motivo $C$ havas bazan datumon $b$ kaj levdatumon $l:K_(n)(omega_(n))$. La sola punkta ĉeftranĉo donas $b$. La voja komputo estas termo de $Id_(K_(n)(omega_(n)))(h_(n)(omega_(n)),l)$, kun $h_(n)$ ricevata de la ordinara aŭ sekventa ĝenerala elimino. La reflekso-komputo de la turo kaj ĝia reindeksado kontrolas la tipon kaj la interŝanĝon de ĉi tiu atesto. La etendoteoremo aplikiĝas por ĉiu $n$. Je $n=1$ ĝi reakiras la cirklon; je $n=2$ la generilo estas duobla vojo super la refleksa buklo, kaj ĝia komputo havas tridimensian ateston. @hott-book

Ĉiu ĉi tia etendo retenas la strukturajn regulojn kaj $J$. Tial la Brown-pruvo aplikata al la etenditaj kuntekstokategorioj plu markas la ĝustajn ekvivalentojn kaj konservas la relativajn vojobjektojn. La etenditaj tradukoj estas strikte inversaj sur tiuj markoj. Apliki la saman Rezk-konstruon liveras la komparon de lokalizoj kaj la sekciajn formulojn en ĉiuj finiaj gradoj. Ekzemple la buklo de la cirklo estas vojo de la bazpunkta anstataŭigo al si en la bildiga spaco el la malplena kunteksto. La bukla kalkulatesto apartenas al la sekva relativa vojospaco.
