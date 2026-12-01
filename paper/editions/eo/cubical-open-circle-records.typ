#import "../../math/notation.typ": base, hcomp, loop, Path

== Malfermaj cirklaj rikordoj kun vojaplikoj <cubical-open-circle-records>

Laboru en la plena CCHM-signaturo de @cubical-calculus. Post la dimensiaj nomoj kaj ajna origina faca restrikto, permesu finian teleskopon de ordinaraj deklaroj de la formoj $x:S^1$ kaj $p:Path_(S^1)(a_0,a_1)$. La finpunktoj estas termoj de la jena fragmento en la antaŭa teleskopo. Cirkla termo uzas cirklan variablon, $base$, $loop(r)$, $hcomp$, sistemon aŭ aplikon $p(r)$ de deklarita voja variablo al dimensia esprimo. La fragmento limigas la enirajn esprimojn. Egaleco estas la juĝa egaleco de la plena signaturo.

*Teoremo.* Egaleco de bone tipitaj cirklaj termoj de ĉi tiu fragmento estas decidebla per finia komparo sur kanonaj kartoj. Aldone al la konstruilaj rikordoj de @cubical-ground-constructors, la rikordoj havas foliojn por cirklaj variabloj kaj por aplikoj de vojaj variabloj ĉe nefinpunktoj. Malsamaj rikordoj sur karto estas apartigeblaj per substituo de konstruilaj termoj kaj vojoj en ĝian ordinaran teleskopon. La pruvo uzas la interpreton per la libera cirklo kaj la sendependan apartigon de ĝiaj fermitaj rikordoj.

=== Normaligo de la rikordoj

Ĉe faca restrikto uzu la ordigitan tabelon de kanonaj kartoj. Sur senfaca karto variablo estas folio, kaj maŝo ĉe finpunkto redonas $base$. Apliko de voja variablo ĉe $r=e$, por $e=0,1$, legas sian deklaritan finpunkton $a_e$ en la antaŭa teleskopo kaj malfortigas la rezulton. Ĉe nefinpunkto konservu la variablan indekson kaj la dimensian esprimon. Plena sistemo aŭ kesto elektas sian branĉon, kun la flanko taksata ĉe la supra finpunkto por kesto. Restanta kesto konservas sian propran facon, la ĉapan rikordon kaj la ordigitan tabelon de flankaj rikordoj sub la freŝa dimensio, kiel en @cubical-ground-constructors. Kanonaj dimensiaj kodoj komparas la argumentojn de maŝrikordoj kaj vojfolioj. La voja finpunkta paŝo povas vastigi la eniran sintakson, sed okazas en pli mallonga ordinara teleskopo. Ĉiuj aliaj rekursiaj inspektoj uzas proprajn konstruilajn kampojn post geometria limigo. La leksikografia mezuro de teleskopa longo kaj konstruila profundo do pruvas finiĝon. La malplena kartotabelo traktas la nulan facon.

Rekonstruu rikordon per la samaj konstruiloj kaj folioj, kun sistemo por ĉiu kartotabelo. Indukto laŭ la antaŭa mezuro montras ke tio rekonstruas la eniron ĝis juĝa egaleco. La finpunktaj, plenfacaj kaj sistemaj reguloj donas pravecon ĉe elektoj, kaj kongrueco kaj lokeco donas pravecon por rekonstruitaj kestoj kaj tabeloj. Aparte egalaj rikordoj donas juĝe egalajn termojn. Por kompleteco sufiĉas apartigi malsamajn rikordojn sur karto.

=== Substituo per cirklaj kaj vojaj markiloj

Skribu $H(z)=hcomp^(i)[]z$ por la konstruilo kun malplena flanko. Ĝia konekta plenigo estas la vojo
$
  F_z(s)=hcomp^(i)[(s=0) mapsto z]z
$
de $z$ al $H(z)$. Oni povas kunligi vojojn inter cirklaj konstruilaj termoj ene de la konstruila fragmento. Se $alpha:a arrow b$ kaj $beta:b arrow c$ estas tiaj linioj, uzu
$
  (alpha ⋅ beta)(s)=hcomp^(i)[(s=0) mapsto a,(s=1) mapsto beta(i)]alpha(s).
$
La du malsupraj randaj ekvacioj donas ĝian tipadon kaj la plenfacaj ekvacioj donas ĝiajn finpunktojn. Inversigo substituas la inversigitan intervalan koordinaton. Estu $R_N$ la inverso de la finia kunligo de $F_(H^k(base))$ por $0 <= k < N$, kun la konstanta linio por $N=0$. Ĝi iras de $H^N(base)$ al $base$.

Ankaŭ ekzistas konstruila linio de $base$ al ajna fermita cirkla rikordo ĉe ajna kubo. Por $base$ prenu la konstantan linion, kaj por $loop(r)$ uzu $s mapsto loop(s and r)$. Por kesto kunligu la pli fruan linion al ĝia ĉapo kun la konekta plenigo de tiu kesto. La rekursio estas sur la ĉapa rikordo. Tio donas la ekzaktajn finpunktojn eĉ kiam la rikordo dependas de la eksteraj dimensiaj nomoj.

Fiksu du rikordojn sur karto kaj supran limon $d$ de iliaj konstruilaj profundoj, kalkulante ĉiun aperon de $H$. Numeru la ordinarajn deklarojn de la karto per $j >= 1$ kaj metu $N_j=(d+1)j$. Asignu al ĉiu cirkla variablo $x_j$ la termon $H^(N_j)(base)$ konstantan laŭ la dimensioj. Asignu al ĉiu voja variablo laŭ la deklarordo. Ĝia jam substituita finpunkto $a_e^*$ estas fermita konstruila termo, ĉar ĉiuj antaŭe asignitaj termoj kaj vojoj estas konstruilaj esprimoj. Elektu linion $R_(j,e)$ de $H^(N_j)(base)$ al $a_e^*$ per kunligo de $R_(N_j)$ kun la ĵus konstruita linio de $base$ al la finpunkta rikordo. Por asigni $p_j$, prenu la vojon abstraktantan $i$ en
$
  P_j(i)=hcomp^(k)[(i=0) mapsto R_(j,0)(k),(i=1) mapsto R_(j,1)(k)] H^(N_j)(loop(i)).
$
La malsupra rando sur ambaŭ finpunktaj facoj estas $H^(N_j)(base)$ per la maŝaj finpunktaj reguloj, kaj la finpunktaj facoj estas disaj. Sur ĉiu el tiuj facoj la plenflanka regulo donas ekzakte $a_e^*$. Tiuj asignoj do difinas unu bone tipitan substituon de la dimensia karto en ĝian ordinaran teleskopon.

Ĉe nefinpunkta esprimo $r$ sur senfaca kubo, la faco $(r=0) or (r=1)$ estas propra. Se ĝi estus plena, la idento de la kubo faktoriĝus tra unu finpunkta faco, igante $r$ tiu finpunkto. Ĝi estas nenula, ĉar vertica substituo taksas $r$ al finpunkto. Tial la fermita rikordo de $P_j(r)$ estas restanta kesto de nenula faco kies ĉapo estas $H^(N_j)(loop(r))$. Tiu priskribo validas ankaŭ sur ĉiu pli malgranda karto kie $r$ ankoraŭ estas nefinpunkto. La cirklaj variablomarkiloj restas samaj sub ĉiu geometria limigo.

=== Malkodigo kaj apartigo

Malkodu la substituitajn fermitajn rikordojn jene. Forigu la komencajn malplenflankajn konstruilojn $H$. Origina ĉeno havas longon $k <= d$. Se la rezulta ĉenlongo estas pli granda ol $d$, ĝi venis de origina ĉeno finiĝanta ĉe cirkla variablo. Ĝia longo estas $k+N_j$ kaj ĝi finiĝas ĉe $base$. Divido per $d+1$ reakiras $j$ kaj $k$. Por longoj ĝis $d$ konservu la ĉenon kaj inspektu ĝian finan kapon. Nenula kesto kies ĉapo estas ĉeno de pli ol $d$ malplenflankaj konstruiloj finiĝanta ĉe nefinpunkta $loop(r)$ kodas $p_j(r)$, kun $N_j$ la ĉapa ĉenlongo. Neniu substituita ordinara kesto havas tian ĉapon. Ĉapo kreskinta el cirkla variablo finiĝas ĉe $base$, unu kreskinta el vojapliko finiĝas ĉe nenula kesto, kaj unu finiĝanta ĉe origina maŝo havas maksimume $d$ malplenflankajn konstruilojn. Oni inspektas la ĉapon ĉe la karto de la kesto mem. Por la ceteraj nenulaj kestoj konservu la facon kaj rekursie malkodu la ĉapon kaj ĉiun ordigitan flankan rikordon. Punktaj kaj maŝaj kapoj estas rekte legataj. Per indukto pri la konstruilaj nodoj, tio priskribas inverson al la substituo sur rikordoj de profundo maksimume $d$. Geometria faco estas sendependa de ordinaraj argumentoj, do substituo konservas la facon kaj la flankkartan ordon de ĉiu origina propra kesto.

Se la eniraj termoj estas juĝe egalaj sur la elektita karto, la substituitaj fermitaj termoj estas juĝe egalaj per substituo. Ili havas identajn rikordojn per @cubical-ground-constructors. Malkodigo donas identajn malfermajn rikordojn. Tio validas sur ĉiu karto, do la karta komparo decidas egalecon. Ĝiaj praveco kaj kompleteco uzas nur la indikitajn konstruilajn komputojn kaj apartigon de fermitaj rikordoj, eĉ se la donita egalecderivaĵo uzas la ceteron de la signaturo. $square$
