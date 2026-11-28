#import "../../math/notation.typ": *
#import "../../math/formulas.typ": cubicalResult, univalenceFormula

= Kuba tipteorio kaj komputa unuvalenteco <cubical-calculus>

En la kuba prezento oni povas enkonduki freŝan dimension aŭ limigi la kuntekston al faco. La logika traduko ankoraŭ legas maldekstran regulon kiel eliminon de la lasta variablo. Voja apliko montras kiel la ĉeftranĉo anstataŭigas dimension, kaj la Glue-kunmeto poste donas la paŝojn de la unuvalenta transporto.

Fiksu apartan CCHM-stilan prezenton kun anotitaj terminoj. Ĝi havas De-Morganajn dimensiojn, faclimigojn kaj sistemojn, $Pi$ kun juĝa $eta$, $Sigma$ kun projekcioj kaj juĝa pareta leĝo, naturajn nombrojn, dependajn vojojn, Kan-kunmeton, Glue-tipojn, unu Russell-universon kaj la kuban cirklon. Malgrandaj tipoj estas fermitaj sub ĉi tiuj konstruoj kaj kongruaj sistemoj. La universo mem estas ĉirkaŭa tipo. Malgranda tipo aperas ankaŭ kiel tipo per la sama anotita esprimo. Ni uzas Path por vojoj. La opcia identectipo de CCHM §9.1, kiu havas markitan konstantan facon kaj striktan $J beta$, apartenas al alia etendo. Sekve la pli frua argumento per $J$ por la senfinia lokalizo estas aplikata al la aksioma teorio kaj ĝiaj HIT-etendoj. @cchm

== Miksitaj kuntekstoj kaj faca lokeco

La tri etendoj estas per termdeklaro $Gamma . A$, freŝa dimensio $Gamma . i$, kaj faclimigo $Gamma . phi$. La dimensioj sur la aro de nomoj $N_(Gamma)$ generas liberan De-Morganan algebron $bb(I)(N_(Gamma))$ kun $0,1,not r,r and s,r or s$. La facoj formas distribuan latison $bb(F)(N_(Gamma))$ kun apartaj atomoj $(i=0),(i=1)$ kaj rilato $(i=0) and (i=1)=0_(bb(F))$. La limigo $(r=1)$ estas la bildo de $r$ sub la latisa mapo kiu sendas $i$ al $(i=1)$ kaj $not i$ al $(i=0)$; metu $(r=0)=(not r=1)$. En la libera dimensialgebro la du pozitivaj kaj negativaj generatoroj restas apartaj antaŭ tiu facprojekcio.

Kolektu la faclimigojn en konjunkcion $mu_(Gamma)$. Skribu ĝian finian disjunkcian normformon per nekonfliktaj kunmetoj de finpunktoj $alpha$. Du dimensioesprimoj estas egalaj en $Gamma$ se ili egalas en la libera algebro post ĉiu finpunkta specialigo $alpha$. Du facoj estas egalaj se $mu_(Gamma) and phi=mu_(Gamma) and psi$ en la faclatiso. Tio realigas la CCHM-kongruecon. Ĉe unu konjunkcio la dimensia kongrueco estas la kerno de finpunkta anstataŭigo, ĉe disjunkcio ĝi estas intersekco, kaj aldone limigi per nova faco signifas kunigi la du kongruecojn. La lasta aserto sekvas per distribuado en la kongrueca latiso; konfliktantaj finpunktoj donas la tutan kongruecon. @cchm

Ekzemple sur la faco $(i=0) or (j=1)$ oni havas $i and not j=0$, ĉar sur ĉiu branĉo unu faktoro estas nula. La operacio $forall i$ lasas nur la branĉon $(j=1)$, kiu ne mencias $i$.

Dimensia anstataŭigo $d$ sendas ĉiun celan nomon al esprimo en la fontaj nomoj, kun ago sur facoj per $(i=epsilon) mapsto (d(i)=epsilon)$. Ĝi estas permesita se $mu_(Delta)≤mu_(Gamma)[d]$. Por ĉiu fonta $alpha$, la normforma disjunkcio de la cela masko estas tiam tuta post la du anstataŭigoj. Iu cela konjunkcio estas tuta, ĉar la sola maksimuma disjunkcia komponanto de la supra faco estas la malplena konjunkcio. La eco $(r=epsilon)=1_(bb(F))$ devigas $r=epsilon$ en la libera dimensialgebro: por $epsilon=1$ latisa normformo devas enhavi la malplenan konjunkcion, kaj por $epsilon=0$ apliku la negacion. Tial $d$ post specialigo per $alpha$ realigas unu tutan celan finpunktan asignadon. Lokaj egalecoj do transportiĝas al la fonto. La sama argumento montras, ke la lokaj egalecoj povas esti kontrolataj sur facoj $phi_(k)$ kiuj kovras $Gamma$, nome $mu_(Gamma)≤⋁_(k) phi_(k)$. La malplena kovro estas la kazo $mu_(Gamma)=0_(bb(F))$.

En la sekventa sintakso termetendoj havas projekcion, lastan termon, sekcion kaj levon, kun la antaŭaj komponantaj kaj rekonstruaj leĝoj. Dimensietendoj havas la samajn operaciojn kun lasta dimensio $i$ kaj sekcio por dimensioesprimo $r$. La facprojekcio $j_(phi):Gamma . phi arrow Gamma$ havas unikan faktorigaĵon de $rho:Delta arrow Gamma$ se $phi[rho]=1_(bb(F))$ en $Delta$. Ĝi havas la samajn komponantojn kiel $rho$. Levo al la faco faktorigas $rho compose j_(phi[rho])$, do ĝia kvadrato estas tirreena. La identeco faktorigiĝas kiam la faco jam estas tuta. Tio donas kanonajn strukturajn izomorfiojn inter $Gamma . 1_(bb(F))$ kaj $Gamma$, inter sinsekvaj limigoj kaj limigo per ilia konjunkcio, kaj inter $(Gamma . i) . (i=epsilon)$ kaj $Gamma$. Faco sendependa de $i$ komutas kun ĝia etendo.

Oni rekonstruas strukturajn sagojn laŭ la celaj deklaroj. Termo estas la sekva ĝustatipa komponanto; dimensio estas fonta dimensioesprimo; faco estas kontrolo, ke la antaŭaj komponantoj faras ĝin tuta. La unusola rekonstrua sago estas komponado de unuopaj projekcioj, sekcioj kaj iliaj levoj. Por la lasta faco uzu la levon de la antaŭa sago post la sekcio de la jam vera reinstancigita faco. Por la lasta termo aŭ dimensio uzu la parigan rekonstruon. Tial same kiel antaŭe la interŝanĝleĝoj bezonas esti generitaj nur por bazaj strukturaj paŝoj. Distribuaj latisegalecoj garantias, ke la facaj flankkondiĉoj estas konservataj sub struktura komponado. La operacio $forall i . phi$ sendas ambaŭ finpunktajn atomojn de $i$ al nulo, konservas ĉiujn aliajn, kaj estas sub $phi$. Ĝi interŝanĝiĝas kun levo al freŝa dimensio, ĉar la aliaj anstataŭigitaj atomoj ne dependas de la freŝa nomo.

Sur kovro $(phi_(k))$ oni formas tipan aŭ terman sistemon el kongruaj branĉoj en $Gamma . phi_(k)$. Por tipoj oni komparas la tipojn sur $phi_(j) and phi_(k)$. Por termoj la branĉoj estas de la sama donita tipo kaj devas egali sur tiuj intersekcoj. Sistemo kun branĉo jam sur la tuta aktuala faco kalkulas al tiu branĉo per la inverso de la tuta facprojekcio. Juĝo valida sur ĉiu membro de la kovro validas en la baza kunteksto. Tial permuto kaj kongrua rafino de sistemo konservas la rezulton, per komparo de branĉoj sur la komuna intersekca kovro. Kovro de nula longo havas flankkondiĉon $0_(bb(F))=1_(bb(F))$ kaj donas la malplenan sistemon; por term-sistemo la tipo jam estas donita. En Kan-esprimo pluraj flankoj formas sistemon nur en la limigo per ilia disjunkcio. Por nula subteno $[]$ estas la malplena sistemo en la nula limigo. @cchm

Por eksplicita reindeksado de sistemo donu la leĝon
$
  Sys[phi_(k) ↦ X_(k)][rho]
    ∼ Sys[phi_(k)[rho] ↦ X_(k)[rho^(+phi_(k))]].
$
La levo al intersekco estas la sama laŭ ambaŭ faktorigoj pro unikeco de facfaktorigo. Tio igas la reindeksitan sistemon bone tipita. Por formaligi juĝan lokecon ankaŭ sur malplena kovro, la kruda sintakso unue registras nur la konstruojn, anotaciojn kaj ampleksojn. Tipkontrolo kaj facaj kondiĉoj estas apartaj juĝoj. Pura malfortigo konservas la variablajn kaj dimensiajn nomojn ĝis renomado. Ĝia kruda limigo iras rekursie en ĉiujn parametrojn, uzas la levon ĉe ligilo kaj la faclevon en branĉo. Ĉe variablo ĝi legas la nomon; ĉe kapita tranĉo $H_(D)[s_(u)]$ ĝi rekonstruas la saman formon kun limigitaj $D,u$. Ĉe alia eksplicita anstataŭigo ĝi komponas kun la limiga sago. Ĉe nuda kapo ĝi aldonas tiun sagon kiel anstataŭigon. La tipita malfortiga regulo identigas la krudan limigon kun la eksplicita limigo. Se la juĝo estas konstruata per kovro, oni unue konstruas ĝiajn krudajn limigojn kaj aplikas lokecon. La kruda $F$-interpreto de limigo estas efektiva renomigo kaj anstataŭigo, kaj $G$ rekonstruas la samajn limigitajn nomojn kaj kaptranĉojn. Tial oni povas traduki la branĉojn antaŭ ol scii la tutan juĝon. La nula kazo uzas la saman regulecon sen branĉpremisoj.

== Maldekstraj reguloj kaj randaj ĉeftranĉoj

Kun datumoj $D$ kaj ĉeftipo $P_(D)$, la maldekstra kapo $H_(D)$ estas termo en $Gamma . P_(D)$. Ĝi interŝanĝiĝas kun $rho^(+P_(D))$. La elimino estas la tranĉo $E_(D)(t)=H_(D)[s_(t)]$. La rezulttipo de aplikado estas la malfortigita $B$ instancigita ĉe la malfortigita argumento; ĝia tranĉo sur abstraktaĵo estas $beta$. La unua projekcikapo de $Sigma(A,B)$ havas tipon $A[pi]$, kaj la dua $B[⟨pi,H_(1)⟩]$. Tranĉi paron donas ĝiajn komponantojn. Rekunmeti la du projekciojn donas la juĝan pareta leĝon. La ĉeftranĉoj de la natura-nombra elimino estas la nula branĉo kaj la sukceda branĉo aplikata al $n$ kaj al la rekursia rezulto ĉe $n$.

Por $C=Path^(i) A a_(0) a_(1)$, vojoabstraktaĵo $⟨i⟩ b$ kontentigas la du juĝajn finojn. Voja apliko al $r$ estas ĉefelimino kun tipo $A[i ↦ r]$. La ĉeftranĉo kun $⟨i⟩ b$ donas $b[i ↦ r]$, kaj la du finpunktaĵaj leĝoj de kapo donas la malfortigitajn $a_(0),a_(1)$. Iliaj komunaj kazoj estas ĝuste la randkondiĉoj de la abstraktaĵo. La voja $eta$-leĝo identigas $p$ kun la abstraktaĵo de ĝia apliko al freŝa $i$. Tiu formo estas ekvivalenta al la CCHM-regulo de egaleco de ĉiuj aplikoj.

Por $D=Glue[phi↦(T,f)]A$, kun $f:Equiv(T,A)$ sur $phi$, la tipo estas juĝe $T$ sur tiu faco. La termkonstruo $glue[phi↦t]a$ postulas $a|_(phi) equiv f(t)$. La ĉefa elimino estas $unglue$ kun rezulto en $A$. Sur $phi$ ĝia kapo estas $f$ aplikata al la lasta variablo. La tranĉo $unglue(glue[phi↦t]a)$ donas $a$, kaj $glue[phi↦b|_(phi)](unglue(b)) equiv b$. Sur tuta faco la gluado donas $t$. La projekcio de la lasta variablo al $T$ uzas la facan tipegalon. Restrikti la ĉeftranĉon al $phi$ komparas $a|_(phi)$ kun $f(t)$, egalaj laŭ la enkonduka premiso. La $eta$-leĝo sur tuta faco donas la originalan $b$. La partaj datumoj vojaĝas laŭ la faclevo. Tiel ambaŭ ordigoj de tranĉo kaj faclimigo estas tipitaj. @cchm

La kuba cirklo havas $base$ kaj $loop(r):S^(1)$ kun $loop(0) equiv loop(1) equiv base$, kaj la homogenan konstruon $hcomp^(i)[phi↦u]u_(0)$. Ĝi havas valoron $u(1)$ sur $phi$. Elimindatumoj estas motivo $C$ sur la cirklo, bazpunkta branĉo $b$ kaj $l:Path^(i) (C[loop(i)]) b b$. Se $v=fill^(i) S^(1)[phi↦u]u_(0)$ estas la plenigo de la cirkla skatolo difinita sube, la tri ĉeftranĉoj donas respektive
$
  E_(D)(base) &∼ b, \
  E_(D)(loop(r)) &∼ l(r), \
  E_(D)(hcomp^(i)[phi↦u]u_(0))
    &∼ kan^(i) (C[v]) [phi↦E_(D^+|_(phi))(u)] E_(D)(u_(0)).
$
En la lasta linio $D^+$ estas la datumaro malfortigita laŭ la nova dimensio. La plenigo donas $v(0)=u_(0)$, $v(1)=hcomp^(i)[phi↦u]u_(0)$ kaj $v|_(phi)=u$. Tiuj juĝaj egalecoj kun reindeksado kontrolas la motivon ĉe ĉiuj flankoj. Ĉe $r=0,1$, unue komputi la konstruon kaj poste tranĉi donas $b$; unue tranĉi donas $l(r)$, kies finpunktoj estas $b$. Sur tuta faco la du ordigoj donas $E_(D)(u[i↦1])$ kaj $E_(D^+)(u)[i↦1]$, egalajn per la levointerŝanĝo. La sekva kompara teoremo inkluzivas ĉi tiujn randajn kazojn. @cchm

== Kan-kunmeto, Glue kaj la universo

Por $Gamma,i:bb(I)⊢A$, parta $u:A$ sur $phi$ kaj $a_(0):A(0)$ kun $a_(0)|_(phi) equiv u(0)$, la kunmeto $kan^(i) A[phi↦u]a_(0)$ havas tipon $A(1)$ kaj limiĝas al $u(1)$ sur $phi$. La dimensio $i$ estas ligita en $A,u$ kaj ne en $phi$. Anstataŭigo agas sur ĉiuj ĉi datumoj per la koncernaj fac- kaj dimensilevoj, kun freŝa nomo por la ligilo. La plena faco donas la saman esprimon kiel ĝia flanko en la tuta kunteksto. Por $j$ freŝa, difinu
$
  fill^(i) A[phi↦u]a_(0)
    :=kan^(j) (A[i↦i and j])
       [phi↦u[i↦i and j], (i=0)↦a_(0)]a_(0).
$
La tri limigoj de ĉi tiu esprimo estas respektive $a_(0)$, la kunmeto kaj $u$. La unua kaj tria sekvas el la plena flankkalkulo. Ĉe $i=1$ uzu $1 and j=j$ kaj forigon de malplena branĉo per lokeco. Transporto $transp^(i) A a_(0)$ estas kunmeto kun nula subteno. Por $S^(1)$, metu la ordinaran kunmeton egala al la homogena $hcomp$-konstruo. Tio donas la cirklan plenigon en la tria ĉeftranĉo. @cchm

La sekvaj juĝaj komputoj estas elektitaj. Skribu $A^(-)=A[i↦1-i]$ por la inversa linio.

- En $Pi_(x:A) B$, ĉe argumento $x_(1):A(1)$ metu $v=(fill^(i) A^(-)[]x_(1))[i↦1-i]$. La apliko de la kunmeto de $mu,f_(0)$ al $x_(1)$ donas $kan^(i) (B[x↦v])[phi↦mu(v)](f_(0)(v(0)))$.
- En $Sigma_(x:A) B$ kun datumoj $w,w_(0)$, metu $a=fill^(i) A[phi↦fst(w)]fst(w_(0))$. La rezulto estas la paro de $kan^(i) A[phi↦fst(w)]fst(w_(0))$ kaj $kan^(i) (B[x↦a])[phi↦snd(w)]snd(w_(0))$. La fina limigo de $a$ kontrolas la duan tipon.
- En $bb(N)$ kunmeto de nula flanko kaj nula komenco donas nulon. Se la flanko kaj komenco estas ambaŭ sukcedoj, ĝi donas la sukcedon de la kunmeto de la antaŭuloj.
- En $Path^(j) A u v$, kun nova voja dimensio $j$ kaj parta vojo $p$, la kunmeto estas
  $
    ⟨j⟩ kan^(i) A[phi↦p(j),(j=0)↦u,(j=1)↦v](p_(0)(j)).
  $
  Vojo-finpunktoj certigas kongruecon. Ĉi tio estas la dependa versio de la Path-komputo en CCHM §4.5, kongrua kun la dependa formado de §9.2. @cchm

Por precizigi la Glue-komputon, ĉi tie ekvivalento $f:T arrow A$ havas kuntireblajn fibrojn $Sigma_(x:T)Path A y (f(x))$. Kun centro $c$, la dua komponanto de atesto de kuntirebleco donas vojon de $c$ al ĉiu elemento $u$. Do oni plilongigas partan elementon de subteno $psi$ per kunmeto kun komenco $c$ kaj tiuj vojoj sur $psi$. Skribu $extendFib(f)[psi↦(t,p)]y$ por ĉi tiu operacio aplikata al la atesto pri la fibro de $f$ super $y$. La atendata limigo sekvas el la kunmeta leĝo.

Alia helpa esprimo estas la konservovojo $pres^(i) f[psi↦t]t_(0)$ por funkcia familio $f:T arrow A$. Metu $v=fill^(i) T[psi↦t]t_(0)$; la vojo estas
$
  ⟨j⟩ kan^(i) A[psi or (j=1)↦f(v)](f(0)(t_(0))).
$
Ĝiaj finoj estas $kan^(i) A[psi↦f(t)](f(0)(t_(0)))$ kaj $f(1)(kan^(i) T[psi↦t]t_(0))$, kaj sur $psi$ ĝi estas konstanta.

En $D=Glue[phi↦(T,f)]A$, prenu partan $b$ sur $psi$ kaj komencon $b_(0)$. Uzu $a=unglue(b)$, $a_(0)=unglue(b_(0))$ kaj $delta=forall i . phi$. La rezulto estas determinita per
$
  a'_(1)&=kan^(i) A[psi↦a]a_(0), \
  t'_(1)&=kan^(i) T[psi↦b]b_(0), &
  omega&=pres^(i) f[psi↦b]b_(0) quad "sur" delta .
$
Sur $phi(1)$ elektu
$
  (t_(1),alpha)=extendFib(f(1))
   [delta↦(t'_(1),omega), psi↦(b(1),⟨j⟩a'_(1))]a'_(1) .
$
La du branĉoj kongruas sur $delta and psi$ per la kunmeta flankkomputo kaj konstanteco de $omega$ tie. Metu $a_(1)=kan^(j) (A(1))[phi(1)↦alpha(j),psi↦a(1)]a'_(1)$. La Glue-kunmeto estas $glue[phi(1)↦t_(1)]a_(1)$. La vojo $alpha$ iras de $a'_(1)$ al $f(1)(t_(1))$, do $a_(1)$ havas la postulatan flankon. Sur $psi$ la Glue-konstruilo reakiras $b(1)$ per la ekspansia leĝo. Kiam la tuta familio de la faco $phi$ estas tuta, ankaŭ $delta$ estas tuta, kaj la rezulto estas $t'_(1)$, la kunmeto en $T$. Ĉi tiu estas la algoritmo de CCHM §6.2 kaj Apendico A. @cchm

Por la Russell-universa kunmeto oni bezonas la fiksan esprimon $lineEquiv^(i) E:Equiv(E(0),E(1))$. Ĝia funkcio estas $f(x)=transp^(i) E x$. Difinu $g(y)=transp^(i) E^(-) y$, $u_(x)=fill^(i) E[]x$ kaj $v_(y)=(fill^(i) E^(-)[]y)[i↦1-i]$. Por la fibro super $y$, la centro estas $(g(y),⟨j⟩theta_(0)[i↦1])$, kie
$
  theta_(0)=fill^(i) E[(j=0)↦v_(y),(j=1)↦u_(g(y))]g(y).
$
Por fibroelemento $(x,beta)$, difinu la inversigitan plenigon kaj ĝian komencon per
$
  theta_(1)&=(fill^(i) E^(-)[(j=0)↦v_(y)[i↦1-i],
                      (j=1)↦u_(x)[i↦1-i]](beta(j)))[i↦1-i], \
  w&=theta_(1)[i↦0].
$
La kuntiriĝo uzas freŝan $k$ kaj la komponaĵon
$
  Xi&=[(k=0)↦theta_(0),(k=1)↦theta_(1),
                (j=0)↦v_(y),(j=1)↦u_(w[j↦k])], \
  d&=kan^(i) E Xi (w[j↦j and k]).
$
Tiam $⟨k⟩(w[j↦k],⟨j⟩d)$ iras de la centro al $(x,beta)$. La $j$-finoj estas $y,f(w[j↦k])$ per la flankoj, dum la $k$-finoj estas la du donitaj fibroelementoj. Abstraktu super $y$ kaj la du projekcioj de fibroelemento por ricevi la elektitan ekvivalencateston. La universa komputo estas
$
  kan^(i) cal(U)[phi↦E] A_(0)
    equiv Glue[phi↦(E(1),lineEquiv^(i)(E^(-)))]A_(0) .
$
La ekvivalento iras de $E(1)$ al la parta komenca tipo $E(0)$, identigita kun $A_(0)$ sur $phi$. La helpaj esprimoj estas ekspansioj uzantaj la jam donitajn formadojn, abstraktadon, projekciojn, vojojn kaj kunmeton. Tio fiksas la esprimon de CCHM §7.1, inkluzive de ĝia direkto. @cchm

== La kuba sintaksa izomorfio

Ĉiu formanta, dekstra aŭ Kan-nodo interŝanĝiĝas kun baza struktura paŝo. Motivo, abstraktaĵo kaj posta familio uzas la koncernan terman aŭ dimensian levon. Partaj datumoj de Glue uzas faclevon; parta skatoldatumo uzas sinsekvajn facan kaj dimensian levojn. Por la kapoj la interŝanĝo estas la levita leĝo de la antaŭa kalkulo. Malkomponaĵo de struktura sago etendas tiujn leĝojn al ajna $rho$. La sekcia komponantleĝo tial donas $E_(D)(u)[rho]∼E_(D[rho])(u[rho])$. Tio aparte kovras la kazon, en kiu dimensia anstataŭigo igas facon tuta aŭ faras $r$ egala al finpunkto.

*Teoremo.* La sekventa kaj la termoflanka sintaksoj havas striktan izomorfion konservantan la tri kuntekstajn etendojn, reindeksadon, sistemojn, Kan-kunmeton, Glue, la universon kaj la cirklon.

#cubicalResult

*Pruvo.* $F$ plenumas la strukturajn operaciojn kaj tradukas ĉiun kapon per la responda elimino sur la lasta variablo. $G$ rekonstruas strukturajn opolojn kun termoj kaj dimensioj, kaj donas al ĉiu elimino la formon $H_(D)[s_(u)]$. El la du komponantoj de sekcio sekvas, ke $F(H_(D)[s_(u)])$ estas la elimino de $F(u)$. La tri specoj de levoj estas konservataj: la termkomponantoj malfortiĝas, la dimensikomponantoj estas ordinaraj algebraj anstataŭigoj, kaj la facoperacio estas unike determinita. Tial la indukto pri termoflanka anstataŭigo estas la sama kiel antaŭe, kun pliaj facaj kaj dimensiaj levoj. Ĉe branĉo de sistemo, sekvi la faclevon aŭ unue limigi estas la sama struktura sago per unikeco.

Por la lokeca regulo, la kruda limigo kaj la interpretado jam komutas antaŭ tipkontrolo. Traduku ĉiun limigitan premison de la kovro, kaj uzu lokecon sur la reindeksita kovro. La regulo de pura malfortigo identigas la tradukitajn limigojn kun la koncernaj eksplicitaj tranĉoj. Poste apliku egalecan lokecon, inkluzive de la malplena kazo. Tiel oni ricevas $G(X[sigma])∼G(X)[G(sigma)]$ ankaŭ kiam la konkluda juĝo ekestis per kovro. La deklar-post-deklara rekonstruo de opolo uzas ĉi tiun saman indukton por la tipo de ĝia sekva komponanto.

La ĉeftranĉoj tradukiĝas al la listigitaj $beta$ kaj randaj komputoj. La $eta$-leĝoj uzas la ĝeneralajn variablojn kaj la sekcian leĝon. Por kunmetaj formuloj la du sintaksoj havas la samajn konstruistojn post ekspansio de aplikoj, projekcioj kaj malgluado en la sekventa flanko. La tipita interŝanĝo kaj ĝia reflektado validas ankaŭ por la ekspansiitaj Glue- kaj universaj helpaj termoj. Ĉiu nova egaleco estas tial transportata en ambaŭ direktoj. La rondiro ĉe kapo denove estas $H_(D[pi])[s_(q)]∼H_(D)[pi^(+P_(D))][s_(q)]∼H_(D)$. Ĉe sago oni rekonstruas ĝiajn komponantojn, ĉe ĉiu alia nodo oni uzas ĝian induktan hipotezon, kaj ĉe lokeco oni traktas la kovrajn premisojn. Tio donas strikte inversajn funktorojn sur la sintaksaj kvocientoj kaj pruvas la ekvivalenton de egalecoj. $square$

== Struktura ordigo kaj paŝa komputo

Ni komparas komputojn per finia administra strategio. Ordigita kruda esprimo havas nomitajn variablojn, la samajn formadojn kaj dekstrajn nodojn, kaj ĉiun eliminon en la formo $H_(D)[s_(u)]$. Ĝi permesas eliminon sur neŭtrala variablo. Ĝi forigas apartan reindeksadon, nudan kapon kaj daŭrignodon per la jena samtempa rekursio. $prep(X,eta)$ laboras kun finia medio de jam ordigitaj komponantoj; $env(rho,eta)$ kalkulas la komponantojn post la koncerna struktura sago.

- Variablo simple relegas sian komponanton. Ordinara formanta, dekstra, sistema aŭ Kan-nodo ordigas la parametrojn kaj retenas la saman nodon. Sub ligilo malfortigu la medion kaj aldonu la novan variablon aŭ dimension. Sur faco limigu la medion per ties reindeksita faco.
- Por nuda $H_(D)$ forigu la lastan komponanton el la medio por ordigi $D$, kaj faru kaptranĉon kun la forigita ĉefa komponanto. Por daŭrigo uzu la saman rezulton kiel nova komponanto en la medio de la daŭrigo. Por $X[rho]$ uzu $prep(X,env(rho,eta))$.
- La mediokalkulo donas la identecon ĉe identeco, du sinsekvajn mediojn ĉe kompono, forgesas la lastan komponanton ĉe projekcio, kaj enmetas la ordigitan termon aŭ dimensiesprimon ĉe sekcio. Ĉe levo ĝi konservas la lastan komponanton dum pretigo de la prefikso. Facfaktorigo konservas la komponantojn, kaj la fina sago donas la malplenan medion.

Ĉi tiu rekursio finiĝas sur la kruda arbo. Strukturaj termŝarĝoj estas subarboj. Rekopii medikomponanton, aŭ renomante malfortigi ĝin, ne ree lanĉas la ordigon de tiu arbo. Se $hat(eta)$ estas la rekonstruita sago, indukto montras sur la krudaj esprimoj, ĝis renomado kaj la dimensia kaj facaj egalecoj,
$
  prep(X,eta)=G(F(X)[F(hat(eta))]).
$
Por nuda kapo la ĉefa termo de la dekstra flanko estas ĝuste la lasta medikomponanto; la aliaj datumoj laŭiras la prefikson. La mediokalkulo komputas komponant-post-komponan kunmeton de opoloj. Ordinara kaptranĉo jam ordigita estas reakirebla laŭ formo per $G F$, do variabloserĉo povas tuj redoni ordigitan komponanton. En bonformaj juĝoj la kompara teoremo atestas ankaŭ la tipon kaj egalon al $X[hat(eta)]$. La lokaj strukturaj leĝoj konstruas ĉi tiun egalecon, kaj ĉe kovra juĝo oni atestas ĝin sur ĉiu faco kaj poste aplikas lokecon. La algoritmo uzas neniun elekton de direkto por la logikaj aŭ Kan-komputoj.

Orda komputpaŝo uzas unu el la listigitaj $beta$-, ĉeftranĉaj, finpunktaj, plenfacaj, aŭ tipo-specifaj Kan-komputoj de maldekstre dekstren, ĉe jam tipita okazo. La termoflanka kalkulo uzas la respondan regulon, kun samtempa anstataŭigo efektivigita rekte. Por ĉiu tia paŝo $t arrow t'$ unu sekventa paŝo, kun administra ordigo antaŭe aŭ poste laŭbezone, donas la ordigitan $G(t')$. Reciproke $F$ legas ĉiun tian paŝon de ordigita esprimo kiel la respondan termoflankan paŝon. Ekzemple la ĉeftranĉo por $(lambda b)a$ produktas $G(b)[s_(G(a))]$, kiun la ordigo legas kiel $G(b[x↦a])$. Voja apliko uzas dimensian sekcion. La dua projekcio uzas la unuan por konverti la tipon. La cirkla homogena branĉo uzas la limigojn de la sama plenigo. Ĉe flanka komputo oni unue limigas kaj poste uzas la inversan strukturon de la tuta facprojekcio. Ĉe Kan-kunmeto la maldekstra tipo kaj la partaj datumoj estas lokaj parametroj de la regulo, kaj la kunmeta ekvacio de $Pi$ observas ankaŭ la aplikan kapon. Ĉi tiuj formoj elĉerpas la elektitajn paŝojn. Sub ligiloj oni levas la medion kaj ŝanĝas la kontekston laŭ la samaj interŝanĝoj. La analoga strategio sen dimensioj kaj facoj ankaŭ donas la unuopan $J$-paŝon de la aksioma fragmento ĉe reflekso. Ĉi tiel la administra strategio estas finia kaj la elektitaj komputoj respondas paŝon post paŝo modulo tiu ordigo.

== Eksplicita komputo de unuvalenta transporto

Por $A,B:cal(U)$, $f:Equiv(A,B)$ kaj $a:A$, uzu la elekton de Apendico B de CCHM
$
  eqToPath(f)=⟨i⟩ E(i), \
  E(i)=Glue[(i=0)↦(A,f),(i=1)↦(B,lineEquiv^(k) B)]B .
$
$k$ estas freŝa, kaj ĉi tie $B$ estas konstanta familio. La Glue-finoj estas $A,B$ juĝe. La inversa operacio sur universo-vojo $p$ estas $lineEquiv^(i) (p(i))$. La Lemo 25 de CCHM konstruas la vojojn por la du inversleĝoj, kaj la Korolario 26 donas unuvalentecon. La ĉi-suba komputo konkretigas ilian transporton en la elektita prezento. @cchm

Metu $T_(B)(y)=transp^(k) B y$. En $kan^(i) E[]a$ la ekstera subteno estas nula; la interna $delta=forall i . ((i=0) or (i=1))$ estas nula ankaŭ. En la komenca Glue-faco $unglue(a) equiv f(a)$, do la baza kunmeto donas $a'_(1)=T_(B)(f(a))$. La inversfiba plilongigo de la fina Glue-ekvivalento nun uzas la malplenan sistemon. Ĝia komenca centro havas unuan projekcion $g(a'_(1))=T_(B)(a'_(1))$, ĉar $g$ estas la inversa transporto de la konstanta $B$. La unua projekcio de la posta kunmeto en la fibro de $lineEquiv^(k) B$ aldonas $T_(B)$ al tiu centro. Sur la fina tuta faco la Glue-konstruilo donas ĝuste tiun unuan projekcion. Tial la juĝa rezulto estas

#univalenceFormula

Nula sistemo en ĉi tiu kalkulo estas legebla laŭ faclokeco. La formulo dependas de la eksplicita elekto $lineEquiv^(k) B$ ĉe la fina faco. Por kompari la rezulton kun $f(a)$, la plenigo de la konstanta familio donas $p_(x):Path B x (T_(B) x)$. Kun $b=f(a)$, kunmetu la inversojn de $p_(T_(B)(T_(B)(b)))$, $p_(T_(B)(b))$ kaj $p_(b)$, en tiu ordo. La kunmeto iras de $T_(B)(T_(B)(T_(B)(b)))$ al $b$. Se $h_(a)$ estas tiu vojo, $⟨j⟩lambda a . h_(a)(j)$ donas la funkcian vojon de la Apendico B. En la sekventa sintakso la sama kalkulo uzas la lokajn Glue-, fac-, projekciajn kaj Kan-regulojn.

Ekzemple se $B=bb(N)$ kaj $f(a)$ jam kalkuliĝis al $suc(0)$, ĉiu $T_(B)$ redonas $suc(0)$ per la kunmeta regulo ĉe la posteulo kaj poste ĉe nulo. Por ĝenerala $B$ la plenigo donas la ĵus konstruitan vojon.

== Redukto ĉe arbitra loko kaj restantaj tranĉoj <cubical-contextual-cuts>

Fiksu la samajn prezentojn de dimensioj kaj facoj ambaŭflanke, kaj disvolvu la derivitajn operaciojn laŭ la samaj difinoj. Ordigita esprimo konsistas el variabloj, konstruoj aliaj ol elimino kaj apudaj tranĉoj $H_(D)[s_(u)]$. Traktu ĉiun tian tranĉon kiel unu nodon kun infanoj $u$ kaj la kampoj de $D$ en la deklaritaj ampleksoj. La gramatiko validas ankaŭ por termoj en tipoj, anotacioj, motivoj kaj branĉoj. Skribu $L(t)$ por la arbo akirita per enmeto de apuda tranĉo ĉe ĉiu elimino en la kruda termo $t$, kun la aliaj konstruoj konservitaj.

*Propozicio.* Elektu aron de la montritaj radikaj kuntiroj, kongruigante laŭ konstruformo kaj la deklaritaj facaj flankkondiĉoj. Fermu sub ĉiuj tipitaj konstruaj lokoj, ankaŭ sub ligiloj kaj en limigitaj kuntekstoj. Sekventa paŝo kuntiras ĉe la responda loko kaj ordigas la rezulton. Neordigita enigo ricevas unu determinitan komencan ordigon. Sur ordigitaj arboj $F$ kaj $L$ estas reciproke inversaj ĝis renomado de ligitaj variabloj. Ĉe ĉiu fiksa tipa rando ili donas izomorfion de direktitaj reduktaj grafeoj. Do forta normaligo kaj kunflueco de tiu sekventa redukto estas respektive ekvivalentaj al la respondaj ecoj de la elektita termredukto.

*Pruvo.* Legi apudan tranĉon unue aplikas la eliminon kun malfortigitaj $F(D)$ al la lasta variablo. La sekcio enmetas $F(u)$ por tiu variablo kaj nuligas la malfortigon sur la parametroj per la projekcia leĝo. Sub ligilo la levo fiksas la novan komponanton. Ĉe faco uzu la unikan faktorigaĵon. Ĉiu alia konstruo estas legata laŭ sia propra formo. Rekursio do donas la inversajn leĝojn kaj ordigon $L(F(S))$ de arbitra enigo $S$. La ĉeftranĉoj kaj la aliaj radikaj paŝoj havas la samajn legatajn kuntirojn. La tipitaj sublokoj en la du arboj sekvas la samajn ĉefajn kaj parametrajn kampojn, do indukto laŭ loko levas kaj reflektas ĉiun paŝon. La komenca ordigo okazas maksimume unufoje kaj ĉiu posta paŝo redonas ordigitan arbon. Per la izomorfio oni transportas senfinajn vojojn kaj kunigojn ambaŭdirekte. $square$

Ekzemple en $Gamma=(n:bb(N))$ prenu rekursiajn datumojn $D$ kun konstanta motivo $bb(N)$, bazo $0$ kaj sukceda branĉo $lambda k. lambda r. suc(suc(r))$. Metu $w=kan^(i) bb(N)[]n$ kaj konsideru $E_(D)(w):bb(N)$. La komenco estas variablo kaj la malplena flanko havas nulan facon. Tial al $w$ aplikiĝas nek la nula aŭ sukceda regulo nek la tutfaca regulo de kunmeto. La rekursiilo ankaŭ ne havas nulon aŭ sukcedon kiel ĉefan argumenton. La aliaj subtermoj estas neredukteblaj. La ordigita normformo do enhavas la tranĉon $H_(D)[s_(w)]$ kun blokita Kan-konstruilo kiel ĉefa termo. Maldekstra regulo kun nura variablo kiel ĉefa supozo ne povas anstataŭigi tiun aperon. Ĉi tiu direktita redukto do ne forigas ĉiujn tranĉojn. @cchm

Por jam ekzistantaj normformoj oni povas uzi maldekstran spinon sen eksplicitaj sekcioj. Komencaĵo estas variablo aŭ konstruo alia ol elimino, kun rekursie prezentitaj infanoj. Ĝin sekvas listo de eliminaj kadroj. Ĉiu kadro konservas la datumojn $D$ en iliaj propraj ampleksoj. Ĝi prenas la legataĵon $u:P_(D)$ de la antaŭa prefikso kiel ĉefan enigon kaj liveras rezulton de tipo $R_(D)[s_(u)]$, per metanivela anstataŭigo. La komencaĵo kaj ĉiu kadro estas permesitaj, se neniu elektita radika kuntiro aplikiĝas. Sekvu la ĉefajn infanojn de normforma arbo por eltiri la liston, kaj enmetu la apudajn tranĉojn ekde la komencaĵo por rekonstrui ĝin. La tipado sekvas el la kapregulo kaj la normaleco el la radika kondiĉo kaj la indukto sur infanoj. La du rekursioj estas reciproke inversaj. Por igi tion procedo de tranĉelimino necesus hereda anstataŭigo, kiu traktas la eblecon ke anstataŭigo de termo aŭ dimensio aktivigas blokitan ĉefan termon. @cubical-directed-reduction analizas la interagon de krudaj kuntiroj kaj facaj egalecoj.

#include "cubical-rule-inventory.typ"
