#import "../../math/notation.typ": Idmap

== Dimensia anstataŭigo ĉe kondiĉaj komputoj <cubical-forcing>

Dimensia anstataŭigo povas ebligi komputon, kiu antaŭe validis sur vera subfaco. Por konservi la restriktitajn datumojn, ni indeksas ilin per ĉiuj allaseblaj partaj finpunktaj asignoj. Asigno $tau$ en $Delta$ estas allasebla se $m_tau <= mu_Delta$. Skribu $r_tau:Delta_tau arrow Delta$ por la specialigo, kiu fiksas la asignitajn dimensiojn al iliaj finpunktoj. La konstruo de @cubical-face-gluing aplikeblas, ĉar ĉiuj eksteraj facdeklaroj fariĝas tutaj.

Por miksita anstataŭigo $rho:Delta arrow Gamma$ ni metas $i=e$ en $F_(rho)(tau)$ se $rho(i)[tau]$ egalas al la finpunkto $e$ en la libera De-Morgana algebro de la restantaj fontaj dimensioj. Tie la du finpunktoj estas malsamaj, do la asigno estas kohera.

*Lemo pri devigitaj finpunktoj.* Por ĉiu dimensia esprimo $r$ kaj faco $phi$ de $Gamma$, en la liberaj algebroj post specialigo validas
$
  r[rho][tau]=e &quad ⇔ quad r[F_(rho)(tau)]=e, \
  phi[rho][tau]=1 &quad ⇔ quad phi[F_(rho)(tau)]=1.
$

*Pruvo.* La barita distribua latiso de la libera De-Morgana algebro estas libera sur la signitaj dimensiaj literaloj. La involucio interŝanĝas la signojn, la konjunkcion kaj la disjunkcion, kio donas la universalan econ de De-Morgana algebro. Finia disjunkcio estas la supro ĝuste kiam laŭ disjunkcia normformo ĝi enhavas la malplenan konjunkcion. La takso, kiu sendas ĉiujn literalojn al nulo, detektas la ĉeeston de tiu konjunkcio.

Skribu $r$ en tiu normformo. Konjunkcio fariĝas la supro post $rho$ kaj $tau$ ĝuste kiam ĉiuj ĝiaj literaloj fariĝas la supro. Tiuj estas precize la literaloj fiksitaj al la supro de $F_(rho)(tau)$. Tio pruvas la kazon $e=1$, kaj la sama argumento por $not r$ donas $e=0$. La mapo de signitaj literaloj al finpunktaj facoj forigas nur kontraŭdirajn konjunkciojn. Tial $(r=1)$ estas tuta ĝuste kiam $r$ estas la supro. Uzu $not r$ por la alia finpunkta atomo. La kondiĉoj por ke disjunkcio aŭ konjunkcio en la faclatiso estu tuta etendas la konkludon al ĉiu $phi$. $square$

$F_(rho)$ estas monotona laŭ inkluzivo de asignoj. Ĝi konservas allaseblecon pro $mu_Gamma[rho][tau]=1$ kaj la lemo. Aplikante la lemon al ĉiu komponento $rho(i)$ en kunmeto, ni ricevas
$
  F_(Idmap)=Idmap, quad
  F_(rho sigma)(tau)=F_(rho)(F_(sigma)(tau)).
$

*Tipita faktorigo.* Metu $d=F_(rho)(tau)$. La kunmeto $rho r_tau$ igas $m_d$ tuta kaj unike faktoriĝas kiel $r_d hat(rho)_tau$, kun $hat(rho)_tau:Delta_tau arrow Gamma_d$. Ĝi unue trairas la facan restrikton, poste ĝian izomorfion kun $Gamma_d$. Ĉiu finpunkto tra kiu ĝi faktoriĝas jam estas devigita en $Delta_tau$, do $d$ estas la plej granda ebla asigno. Por $tau subset.eq tau'$, la restriktoj inter la specialigitaj fontaj kaj celaj kuntekstoj donas komutan kvadraton. Ambaŭ vojoj egalas post sekvigo per $r_(F_(rho)(tau))$, do validas la unikeco de faktorigo. La sama unikeco por kunmeto donas
$
  hat(rho sigma)_tau = hat(rho)_(F_(sigma)(tau)) hat(sigma)_tau.
$
La argumento uzas unikecon de termokomponantoj kaj la facan faktorigan leĝon. Se $t_d$ estas la datumo ĉe $d$, la reindeksita datumo ĉe $tau$ estas
$
  (t[rho])_tau = t_(F_(rho)(tau))[hat(rho)_tau].
$
La komutaj kvadratoj konservas koherecon de la datumoj, kaj la kunmeta formulo donas striktan funktorecon sur la juĝaj klasoj de @cubical-face-gluing. Por konkretaj reprezentantoj la formulo donas unu tabelan serĉon kaj unu tipitan restan anstataŭigon. Egaleco de normkodoj bezonas ankaŭ la operaciojn pri objektaj termoj.

Ekzemple, se $i$ iras al $j and k$, tiam $j=0$ devigas $i=0$, kaj $j=k=1$ devigas $i=1$. Fiksi nur $j=1$ lasas $i$ neasignita kaj donas restan esprimon $k$. Do la voja kadro elektas la finpunktojn en la unuaj du partoj kaj restas apliko laŭ $k$ en la lasta. La resta anstataŭigo konservas kaj reflektas la finpunktajn provojn en la elektita parto. Tio aplikeblas al plenaj sistemoj, finpunktoj de vojoj kaj bukloj, kaj tutaj facoj de kompono kaj Glue.

Naturnombra komputo ankaŭ povas kontroli, ĉu ĝia parta flanko prezentas unu saman konstruilon tra la tuta reindeksita amplekso. Tia implica provo determinas kribrilon de anstataŭigoj, kiu ne nepre estas reprezentebla per unu faco en la origina kunteksto. Por ĝi necesas reindeksi la flankkondiĉon mem laŭ @cubical-nat-guards.

== Tranĉkalkulo por kontrolitaj normalaj maldekstraj spinoj <cubical-ready-cuts>

La spina prezento de @cubical-contextual-cuts klasifikas la normformojn jam ekzistantajn por donita redukta rilato. La jenaj hipotezoj donas tutan konstruon el la lokaj operacioj sur normaj datumoj.

1. Kompleta kodo havas kontrolitan juĝon de la origina kuba kalkulo kaj tipitan relegadon. Termaj kodoj konservas maldekstrajn spinojn, formajn datumojn kaj bezonatajn stabiligitajn facajn datumojn. Ĉiu kampo estas kontrolita en sia propra amplekso. Kompleta kodo ne enhavas pritraktotan eksplicitan anstataŭigon nek aktivan ĉeftranĉon de la reviziita kalkulo. Kodkomparo estas donita kongrueco, kaj egalaj kodoj havas juĝe egalajn relegadojn.
2. Variabla reflektado, kontrolita konvertado kaj faca restrikto agas sur la kodoj. Ĉiu primitiva regulo havas tutan operacion sur siaj kompletaj kampoj. Ligita kampo estas kompletigita en la levita kunteksto. Sistemoj kaj la loka regulo akceptas koherajn erojn sur iliaj facoj, kun malplena enigo ĉe nula faco. Bezonatas operacioj por formado, enkonduko kaj kadroj de produtoj, sumoj, dependaj vojoj, naturaj nombroj kaj la cirklo, kaj ankaŭ por sistemoj, Glue kaj ĝia elimino, la universo, kompono kaj homogena kompono. La operacio liveras kompletan kodon, kies relegado juĝe egalas al la primitiva regulo aplikita al la eniraj relegadoj.
3. La operacioj konservas komparon kaj plenumas la primitivajn ekvaciojn. Tio inkluzivas reindeksadon sub ligiloj, ĉefkomputon, vastigojn kaj la ekvaciojn de Kan kaj Glue. Operacio komutas kun restrikto de siaj eniroj. Restrikti lokan kungluaĵon redonas la erojn, kaj kodoj egalaj sur kovro kompariĝas kiel egalaj. Tial komparo kongruas kun komuna rafino. Facaj ligiloj uzas unikan faktorigon, kaj iliaj finiaj facdatumoj reindeksiĝas per @cubical-forcing.
4. Relegi kompletan kodon kaj ree apliki la koncernajn operaciojn al la konservitaj kompletaj kampoj, kun reflektitaj variabloj sub ligiloj, redonas la kodon. Ĉe spino oni reludas la radikon kaj poste ĉiun kadron, kaj ĉe stabiligitaj datumoj la komponantojn kaj ilian kungluadon.

La operacioj laboras sur kompletaj eniroj. Kompona operacio devas trakti la dependajn Kan-regulojn, inkluzive de la rekursiaj komputoj estigitaj de iliaj dekstraj flankoj. Neŭtrala eniro bezonas permesatan stabiligitan kodon. La korekteco de relegado kaj la komparo inter malsamaj operacioj estas du apartaj pruvodevoj.

*Teoremo pri hereda kunmeto.* Sub la supraj kondiĉoj, kompletaj maldekstraj spinoj akceptas tutan samtempan anstataŭigon per ajna tipita opo de kompletaj komponantoj. La relegado apartenas al la origina juĝa klaso de la anstataŭigo, kaj la leĝoj de idento kaj asociiĝo validas laŭ kodkomparo. Ĉiu bonformita preparita pruvo estas kunmetebla en kompletan spinon.

*Pruvo.* Interpretu kontrolitan derivaĵon super $Gamma$ en medio super $Delta$. Variablo legas sian eniron. Ĉe terma ligilo levu la medion per reflekto de la lasta variablo, ĉe dimensia ligilo aldonu freŝan dimension, kaj ĉe faca ligilo uzu restrikton al la retrotirita faco kaj ĝian unikan faktorigon. Rekursiu pri la striktaj subderivaĵoj kaj poste apliku ilian primitivan operacion. La tipo de dependa kampo venas de la relegadoj de la pli fruaj kampoj. La leĝoj pri relegado kaj la kontrolita konvertado donas la bezonatan limon. Ĉe la loka regulo rekursiu sur ĉiu membro de la kovro. La relegadoj egalas al la sama restriktita termo sur interkovroj, do eblas kunglui. Sur la nula faco ne estas rekursiaj premisoj. La donitaj tutaj operacioj pritraktas la nove aktivajn ĉefkadrojn.

Por kompleta spino uzu la kontrolitan derivaĵon de ĝia relegado. Interpretu la radikon kaj poste ĉiun kadron en la donita medio. La kompleta rezulto de la antaŭa kadro estas la ĉefa eniro de la sekva operacio. Tiel la kalkulo ne bezonas konstrui eksplicitan anstataŭigon en kruda sintakso. La reflektita identa medio interpretas ajnan preparitan pruvon. La pruvo pri komparo estas indukto sur la derivaĵo de egaleco. La primitivaj ekvacioj kaj kongrueco sekvas de la leĝoj de la operacioj, kaj loka egaleco estas kontrolata sur komuna rafino. Egalaj relegadoj interpretataj en la identa medio donas egalajn kodojn. La reluda leĝo redonas la originajn kodojn. La identa anstataŭigo kaj ambaŭ ordoj de kunmeto havas egalajn relegadojn, do ankaŭ egalajn kodojn. $square$

Por funkciiga prezento, formu finian dependografeon de la kontrolitaj operacioj kaj tranĉoj. Dependa kampo aŭ indekso referencas al la pli frua premiso, kiu donas ĝian valoron. Nodo fariĝas elektebla kiam ĉiuj ĝiaj eniroj estas kompletaj. Ĝia kuntiriĝo funkciigas la primitivan operacion aŭ la heredan kunmeton ĉe tranĉo, kaj konservas la kompletan rezulton.

*Funkciiga korolario.* Ĉiu sinsekvo de kuntiriĝoj ĉe elekteblaj nodoj estas forte normaliĝanta, kaj la rilato kunfluas laŭ kodkomparo. Ĉiu fina grafeo produktas kompletan kodon sen pritraktotaj tranĉoj, kun relegado en la origina juĝa klaso.

*Pruvo.* Ĉiu kuntiriĝo strikte malpliigas la nombron de nekompletaj nodoj. Se tiu subgrafeo estas nemalplena, ĝia sencikla strukturo donas nodon sen nekompletaj eniroj. Tiu nodo elekteblas. Taksi laŭ dependordo donas kompletan valoron al ĉiu nodo. Ĉiu alia ordo konservas tiun valoron laŭ indukto sur la dependecoj kaj kongrueco de la operacioj kun koda komparo. Ĉiuj sinsekvoj do povas atingi egalajn finajn statojn. $square$

La korolario koncernas la precizan ordigon de la kontrolitaj operacioj. Ankoraŭ necesas konstrui la tutajn kaj kohere kompareblajn objektajn operaciojn por la kompleta De-Morgana signaturo. Aparte, la resta terma anstataŭigo de @cubical-forcing povas igi neŭtralan termon konstruilo aŭ malkaŝi tipkodon bezonatan por Kan-komputo.
