#import "../../math/notation.typ": *
#import "../../math/formulas.typ": nestedPolynomialFormula, sphereTower

= Pli altaj induktaj tipoj <higher-inductive-types>

== El signaturo al induktaj reguloj <hit-signature-rules>

Ni uzas la signaturojn de pli altaj induktaj-induktaj tipoj de Kaposi kaj Kovács. Signaturo $Xi$ estas finia teleskopo en ekstera parametrokunteksto $Gamma$. Ĉiu deklaro povas dependi de pli fruaj deklaroj. La gramatiko permesas universon de kodoj, produktojn kun malkodita malgranda domajno, identectipojn de malgrandaj tipoj, identecojn inter kodoj, kaj produktojn indeksitajn per eksteraj tipoj. La limoj al produktaj domajnoj certigas striktan pozitivecon. La du signaturaj $J$-reguloj havas propozician komputon ĉe reflekso. Tiel la sama gramatiko priskribas reciproke indeksitajn tipojn kaj konstruilojn kun finidimensiaj limoj de ajna grado. Ekstera indeksa tipo povas havi senfine multajn elementojn. @kaposi-kovacs-hiits

La komparo estas relativa al gastiga termokalkulo kaj sekventkalkulo kun la strikta komparo de @eq-cwf. Por traduki la tutan gramatikon necesas taŭga universa hierarkio, unueca tipo, $Pi,Sigma$ kun juĝaj $beta,eta$, kaj $Id,J$ kun juĝa reflekso-komputo. La malforta komputo en la signaturo restas atesto en la montrita algebro kaj ĝia sekcio. La gastigo povas uzi hierarkion de Tarski-universoj, kodon por ĉiu universo en la sekva nivelo, kaj kodlevojn kongruajn kun identeco, kunmeto, malkodado kaj kodkonstruiloj. Ĉiu nova kodkonstruilo havas dekstran regulon kun reindeksado laŭ siaj ligiloj. Elimino de la unueca tipo uzas kapon kaj ĉeftranĉon sur ĝia konstruilo. La $eta$ por sumo havas la lokan regulon $pair(fst(q),snd(q))∼q$, kiun oni reindeksas per sekcio. La argumentoj de @dependent-calculus etendas la striktan komparon al ĉi tiuj reguloj.

Kalkulu rekursie la algebron $cal(A)(Xi)$, la montritan algebron $cal(D)(Xi,a)$ kaj ĝian sekcion $cal(S)(Xi,a,d)$. Ĉiu paŝo aldonas kampon kies tipo dependas de la prefikso. Projekcio kaj rekonstruo per paraj termoj, kun $Sigma$-$beta eta$, donas la teleskopan formon. Se la unueca tipo havas nur $beta$-regulon, konservu ĝian komencan kampon. @kaposi-kovacs-hiits

1. Deklaru la kampojn de $cal(A)(Xi)$ sinsekve kiel konstruilojn $a^*$. En la tipo de nova kampo enmetu la jam deklaritajn komponantojn. Malkodu la kodon de tipfamilio por ricevi la tipon.
2. La kampoj de $cal(D)(Xi,a^*)$ liveras la motivojn kaj branĉojn $d$. Ĉe identeco la montrita branĉo komparas la transportitan komencan valoron kun la fina valoro. Ripetado donas la sekvajn koherojn.
3. En $cal(S)(Xi,a^*,d)$ aldonu sekcian operacion por ĉiu kampo, uzante pli fruajn kampojn en ĝia tipo. Por tipfamilio la produktoj pretigas la indeksojn, kaj la universa kazo liveras elimindependan funkcion sur la elementoj de tiu familio. La punktaj kaj vojaj kampoj donas atestojn pri komputo. Pli fruaj atestoj povas esti necesaj por transporti ambaŭ finojn en la saman fibron.

La sama procedo por la algebra homomorfio $cal(M)(Xi,a^*,a)$ liveras rekursion kun mapoj al cela algebro kaj atestoj pri konservado de ĝiaj konstruiloj. Difinitan rekursion oni anstataŭe tradukas laŭ ĝia difino. Por ekzemplo de pli alta limo, estu $p,q:x=y$ kaj $L(r)=DPath_(C)(r;d_x,d_y)$. La montrita branĉo por $theta:Id_(Id_(A)(x,y))(p,q)$ havas tipon $Id_(L(q))(tr_(L)(theta,d_p),d_q)$. La sekcia kampo komparas la agon de la sekcio kun tiu branĉo, uzante la pli fruajn punktajn kaj vojajn komputojn. @kaposi-kovacs-hiits

== Lokaj reguloj kaj la unuforma komparo <hit-signature-metatheorem>

Malfermu la produktojn de eliminkampo kaj elektu ĝian lastan argumenton kiel ĉefan termon. La indeksoj, motivo kaj branĉoj estas la datumoj $D$. La ĉefa tipo estas $P_D$, kun rezultfamilio $R_D$ en $Gamma . P_D$. Al la termoregulo $e_D(u):R_D[s_(u)]$ respondas la sekventa kapo $H_D:R_D$ ĉe la lasta supozo, kun $E_D(u)=H_D[s_(u)]$. Abstraktado kaj $Pi$-$eta$ redonas la funkcian formon. Por traduki regulan tipon, prenu projekciojn por variabloj, traduku korpojn sub iliaj ligiloj, uzu dekstrajn regulojn por konstruiloj kaj atestoj, kaj kapon kun sekcio por elimino. La dekstraj interŝanĝoj reindeksas ĉiun argumenton laŭ ĝia liganta teleskopo. La kapinterŝanĝo estas $H_D[rho^(+P_D)]∼H_(D[rho])$. Aldonu la atestojn kiel dekstrajn regulojn de iliaj identectipoj. Por aldone donita bone tipita juĝa kalkulo $e_D(c(v)) equiv b_D(v)$, aldonu ĉeftranĉon de $H_D[s_(c(v))]$ al la tradukita dekstra flanko. Tiuj lokaj ekvacioj generas la sekventan kongruon.

*Teoremo.* Por ĉiu bonformita tia signaturo super la gastiga teorio, la du generitaj sintaksaj kvocientoj estas strikte izomorfaj kiel CwF-oj. La izomorfio konservas konstruilojn, indukton kaj rekursion, kaj la donitajn propoziciajn kaj juĝajn komputojn. La komparo komutas kun anstataŭigo de eksteraj parametroj kaj permesas iteraci la etendon.

*Pruvo.* Levo tra liganta teleskopo komutas kun kunmeto, ĉar en ĉiu etendo la prefikso estas la antaŭa levo kaj la nova komponanto estas la lasta variablo. Tio kontrolas anstataŭigon pri variabloj, paroj, kaj ĉiuj ordinaraj kaj novaj dekstraj konstruoj laŭ iliaj ligiloj. En la eliminkazo,
$
  E_D(u)[rho] &∼ H_D[s_(u) rho] \
              &∼ H_D[rho^(+P_D)][s_(u[rho])] \
              &∼ E_(D[rho])(u[rho]).
$
Ĉi tiu indukto reindeksas ankaŭ la finojn de atesto, inkluzive de transportoj konstruitaj per $J$. La lego $F$ sendas la kapon al la termoflanka elimino ĉe la lasta variablo kun malfortigitaj datumoj. La traduko $G$ sendas termoflankan eliminon al la tranĉo de kapo kontraŭ sekcio. Samtempa indukto pri juĝoj, egalecoj kaj anstataŭigaj opoj uzas la kalkulon supre por ĉiu ligilo kaj la antaŭajn kampojn por ĉiu nova tipo. La interŝanĝoj iĝas anstataŭigoj kaj la ĉeftranĉoj iĝas la donitaj juĝaj komputoj, kaj inverse. Propozicia atesto tradukiĝas kiel termo. En la rondiro la dekstraj reguloj sekvas el la hipotezoj pri siaj argumentoj. Por elimino oni uzas $pi s_(u)=Idmap$ kaj $q[s_(u)]=u$. Por kapo la reveno estas $H_(D[pi])[s_(q)]∼H_D[pi^(+P_D)][s_(q)]∼H_D$, ĉar la kunmetaĵo havas la komponantojn de identeco. Daŭrigoj revenas per la loka sekcia ekspansio. La sama pruvo aplikiĝas al rekte donitaj tipitaj reguloj de ĉi tiu formo, do la jenaj ekzemploj povas uzi ĉirkaŭajn tipojn kaj juĝajn punktokomputojn. La teoremo komparas libere generitajn sintaksojn. Ekzisto de algebroj kun elimino en aparta modelo estas alia demando. $square$

Por ekstera malgranda tipo $A$, la arba konstruilo $upright("node"):((a:A) arrow T) arrow T$ povas havi senfine multajn branĉojn. Ĝia metodo ricevas $f:(a:A) arrow T$ kaj induktan datumon $(a:A) arrow C(f(a))$. Kun juĝa punktokomputo la ĉeftranĉo donas $lambda a. E_D(f(a))$ al la metodo sen listigi la elementojn de $A$.

== Komparo de dependaj ligaj reguloj <hit-binding-rules>

La kapkonstruo aplikiĝas ankaŭ al aparte donitaj tipitaj reguloj. Tenu prefikson $D$ de la ordigitaj argumentoj en $Gamma$, kaj prezentu la tutan dependan sufikson ekde la unua elektita ĉefargumento per teleskopo $T_(D)$. Ordinara termo fariĝas kampo. Se premiso donas $b:B$ sub lokaj ligiloj $Theta$, uzu kampon $Pi_(Theta) B$, plenigu ĝin per abstraktado kaj retrovu la premison per apliko. La operacioj estas inversaj per $beta eta$ kaj komutas kun reindeksado. Tipa argumento en la sufikso povas uzi kodon jam specifitan de la prezento. Juĝa kondiĉo limiganta la argumentojn bezonas propran reprezenton. La regulo devas esti bona ĉe la generala opo de la deklaritaj kampoj. @bauer-haselwarter-lumsdaine

Ekzemple, por $a:A$, $b:B(a)$ kaj metodo $d(z):L(a,b,z)$ sub $z:C(a,b)$, la teleskopo havas $x:A$, $y:B(x)$ kaj $f:Pi_(z:C(x,y)) L(x,y,z)$. La konkreta sekcio havas komponantojn $(a,b,lambda z.d(z))$, do sufiĉas metodo ĉe la elektita paro. Skribu $pi_(D):Gamma . T_(D) arrow Gamma$ por la projekcio, $q_(D)$ por la generala opo kaj $s_(u)=⟨Idmap,u⟩$ por la sekcio. Anstataŭigu $e_(D)(u):R_(D)[s_(u)]$ per kapo $H_(D):R_(D)$ en $Gamma . T_(D)$ kun interŝanĝo $H_(D)[rho^+]∼H_(D[rho])$ tra la tuta teleskopo. Traduku eliminon al kapo kun sekcio rekursie en la flankoj kaj en la premisoj de ĉiu donita ekvacio, levante tra ĝiaj ligiloj. Propozicia komputo restas termo de la tradukita identectipo.

*Propozicio.* La du kategorioj de striktaj modeloj estas izomorfaj super la kategorio de CwF-modeloj kun elektita strukturo de la komuna gastiga teorio. Legu kapon kiel $e_(D[pi_(D)])(q_(D))$, kaj rekonstruu termon kiel $H_(D)[s_(u)]$. La komponantoj de levo estas $rho pi_(D[rho])$ kaj $q_(D[rho])$, do reindeksado de la termo donas kapinterŝanĝon. Unikeco de komponantoj donas $rho^+s_(u[rho])=s_(u)rho$, tiel kapinterŝanĝo donas reindeksadon en la alia direkto. La du rondiroj uzas $pi_(D)s_(u)=Idmap$, $q_(D)[s_(u)]=u$ kaj $pi_(D)^+ s_(q_(D))=Idmap$. Indukto pri ligaj esprimoj do konservas ĉiujn premisojn kaj konkludojn de la ekvacioj. Ĉar striktaj sagoj konservas projekciojn, generalajn opojn kaj sekciojn, la mapoj estas inversaj ĉe modeloj kaj sagoj. La liberaj modeloj donas striktan sintaksan izomorfion. Ĉi tio kovras donitajn regulojn de pli alta indukto en la priskribita formo. Derivi novan induktoprincipon kaj konstrui algebron en difinita modelo estas apartaj taskoj. $square$

== La cirklo kun juĝa punktokomputo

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

== Nestitaj polinomaj argumentoj <hit-polynomial-arguments>

El eksteraj formoj $S,T$ kaj familioj de pozicioj $E,B$ oni povas disvolvi la kunmeton de polinomoj al unu argumenta teleskopo.
#nestedPolynomialFormula

Por $(s,h):P(Q(X))$ metu $g(e)=fst(h(e))$ kaj $f(e,b)=snd(h(e))(b)$, kaj redonu $((s,g),f)$. La inverso redonas $(s,lambda e. pair(g(e),lambda b. f(e,b)))$. Ambaŭ kunmetoj estas juĝe identaj per la $beta eta$-leĝoj de $Pi, Sigma$ kaj komutas kun reindeksado. Indukto traktas ĉiun finian neston. Por la formo $w:S'$ kaj argumento $f:E'(w) arrow X$, la rekursiaj hipotezoj de la motivo $C$ formas $Pi_(b:E'(w)) C(f(b))$. Pli altaj randoj esprimeblaj post la disvolvo retenas siajn atestojn per la sama transformo de la finpunktoj. Tiel aplikiĝas @hit-signature-metatheorem. Opaka ekstera operatoro postulas apartan pruvon de strikta pozitiveco kaj dependan levon de la motivo. @kaposi-kovacs-hiits

=== Indeksita kunmeto kaj ĝia dependa motivo <hit-indexed-polynomials>

Por eksteraj indeksaj tipoj $I,J,K$, prenu formojn $S(i),T(j)$, poziciojn $E(i,s),B(j,t)$ kaj indeksmapojn $n(i,s,e):J,m(j,t,b):K$. Metu $P(Y)(i)=Sigma_(s:S(i)) Pi_(e:E(i,s)) Y(n(i,s,e))$ kaj $Q(X)(j)=Sigma_(t:T(j)) Pi_(b:B(j,t)) X(m(j,t,b))$. La kunmetitaj formoj, pozicioj kaj indeksoj estas
$ W(i) &= Sigma_(s:S(i)) Pi_(e:E(i,s)) T(n(i,s,e)), \
  D(i,(s,g)) &= Sigma_(e:E(i,s)) B(n(i,s,e),g(e)), \
  r(i,(s,g),(e,b)) &= m(n(i,s,e),g(e),b). $
La striktaj inversoj inter $P(Q(X))(i)$ kaj $Sigma_(w:W(i)) Pi_(d:D(i,w)) X(r(i,w,d))$ uzas $g(e)=fst(h(e))$, $f(e,b)=snd(h(e))(b)$ en unu direkto kaj $h(e)=pair(g(e),lambda b.f(e,b))$ en la alia. La sama $r$ indekso tipigas la poziciojn. La rondiroj estas juĝe identaj per $Pi, Sigma$-$beta eta$, kaj la mapoj komutas kun reindeksado.

Por motivo $C(k,x)$ ĉe $x:X(k)$, la disvolvitaj hipotezoj estas $Pi_(d:D(i,w)) C(r(i,w,d),f(d))$. Abstraktado laŭ $e$ kaj $b$ kaj ĝia inverso per la du projekcioj redonas la nestitan motivon. $Sigma$-$eta$ vicigas la rezultindeksojn, kaj $Pi$-$eta$ redonas la funkcion. Prenu $I=K$ por rekursia konstruilo al $X(i)$. La kalkulo ripetiĝas ĉe ĉiu finia nesto, kaj @hit-binding-rules tradukas la randojn kaj komputregulojn bonajn post la disvolvo.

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
