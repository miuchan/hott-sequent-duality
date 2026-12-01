#import "../../math/notation.typ": Map
#let colim = math.op("colim", limits: true)

== Limaj stadioj de rekursiaj testmodeloj <hit-recursive-test-towers>

Uzu la bonordigitan signaturon de @hit-recursive-test-models. Por antaŭa parto de longo $beta$, skribu $cal(L)_beta$ por ĝia testalgebra lokalizo, $U_beta$ por ĝia forgesa funktoro al la fiksa kategorio $cal(V)=cal(S)^S$ de familioj de spacoj, kaj $F_beta$ por la maldekstra adjunkto. Por $beta <= gamma$, skribu $R_(gamma,beta)$ por limigo.

*Teoremo.* Ĉe nenula malgranda lima ordinalo $lambda$, la kanona limigo
$
  J:cal(L)_lambda arrow lim_(beta<lambda) cal(L)_beta
$
estas ekvivalento super $cal(V)$. Kune kun @hit-coherent-recursive-boundaries, tio priskribas la testmodelojn per sinsekvaj koheraj ĉelaj plivastigoj, kun limoj ĉe limaj stadioj.

*Pruvo.* La testaj malfortaj ekvivalentoj de kubaj antaŭfaskoj estas fermitaj sub filtritaj kolimoj. La nervoj de la kategorioj de elementoj detektas ilin. En ĉiu simpleca grado tia nervo registras finian ĉenon de kubaj mapoj kaj unu antaŭfaskan elementon, do ĝia formado komutas kun filtritaj kolimoj. Simplecaj malfortaj homotopiaj ekvivalentoj estas fermitaj sub filtritaj kolimoj, ekzemple per la finia-simpleksa konstruo de la Kan-anstataŭigo $upright("Ex")^infinity$ kaj la finiaj testoj por homotopiaj grupoj. Ordinaraj filtritaj kolimoj en testaj portantoj do kalkulas iliajn derivitajn kolimojn per projekcia anstataŭigo kiel en @hit-finitary-tree-monad. La forgesaj funktoroj antaŭ lokalizo kalkulas filtritajn kolimojn ĉe la portantoj, kaj iliaj lokalizoj konservas ilin per la sama anstataŭiga kalkulo. Detekto ĉe la portantoj do montras, ke ankaŭ la limigoj konservas tiujn kolimojn. Ili ankaŭ konservas geometriajn realigojn per la sama detekta argumento uzante @hit-recursive-test-models. Sekve ambaŭ specoj de kolimoj en la lima kategorio $cal(L)=lim_(beta<lambda) cal(L)_beta$ estas kalkulataj ĉe ĝiaj stadioj. Ĝia forgesa funktoro $U$ al $cal(V)$ reflektas ekvivalentojn kaj konservas geometriajn realigojn. Ĉiu $U_beta$ havas tiujn ecojn kaj identigas la limigitajn portantojn kun la komuna portanto.

Por familio $V$ en $cal(V)$ difinu kandidaton $F V$ por la libera objekto en $cal(L)$ per
$
  (F V)_beta = colim_(beta <= gamma < lambda) R_(gamma,beta) F_gamma(V).
$
La transira mapo venas de la inkludo de liberaj termoj ĉe $gamma$ en pli postan parton. Ĝi sendas ĉiun formalan generanton al la sama etikedita folio. Tiuj mapoj estas naturaj kaj komutas kun komponado jam sur la liberaj algebroj antaŭ lokalizo. Ilia lokalizo estas la kohera sistemo uzata en la formulo. Limigo konservas la indikitajn filtritajn kolimojn kaj pasi al pli posta fina segmento estas kunfine. La formulo do difinas objekton de la limo, funktorecan en $V$.

Por $D$ en $cal(L)$, la mapa spaco de $F V$ al $D$ estas la limo de
$
  Map_(cal(L)_beta)(R_(gamma,beta) F_gamma(V),D_beta)
$
sur paroj $beta <= gamma < lambda$ kun sagoj al komponante pli malgrandaj indeksoj. Por vidi la formulon per iteraciitaj limoj, projekciu la kategorion de paroj sur la unuan indekson. En la koma kategorio por la dekstra Kan-etendo ĉe $beta$, objekto $(beta',gamma')$ havas $beta' <= beta$. Sendi ĝin al $(beta,max(beta,gamma'))$ estas dekstra adjunkto al la inkludo de la fibro super $beta$. Tiu fibro do estas komenca por la limkalkulo, kaj donas la bezonatan internan limon de la fina segmento. La diagonalo $delta mapsto (delta,delta)$ ankaŭ estas komenca por la limkalkulo. Ĝia koma kategorio super $(beta,gamma)$ estas la kontraŭa kategorio de la fina segmento $delta >= gamma$, kun fina objekto $gamma$. Sur la diagonalo la libera adjunkto identigas la mapajn spacojn kun $Map_(cal(V))(V,U D)$. La transiroj apartenas al tiu sama mapa spaco, ĉar inkluzivoj de liberaj termoj konservas la etikeditan folion kiu difinas la unuon de la libera adjunkto, kaj la datumoj de la limo identigas la portantojn de $D$. Tio pruvas la adjunkton $F ⊣ U$. La teoremo de Barr–Beck aplikiĝas al $U$ per la jam pruvitaj ecoj pri realigo kaj detekto. @lurie-higher-algebra

La inkluzivoj de la termoj de antaŭaj partoj en la plenajn termojn donas $F V arrow J F_lambda(V)$. Ĉe la portantoj tio estas la ekvivalento de la filtrita unio de la antaŭaj partoj al la plena antaŭfasko de liberaj termoj. Ĉiu finia termo uzas deklarojn sub iu stadio, eĉ kun nelinia randa substituo. Pli posta regulo ne identigas du malnovajn normalajn formojn. Ĉe ĉiu kubo ĝi eliminas nur etikedon de sia propra deklaro per pli fruaj datumoj, kaj la restantaj etikedoj daŭre donas la liberan signaturon. Ordinaraj filtritaj kolimoj de portantoj kalkulas la derivitan kolimon, do la reflektado de ekvivalentoj pruvas la liberan komparon. Ĝi kongruas kun la unuoj de la liberaj adjunktoj per la sama formulo de etikedita folio. Aparte, la komparo sur mapoj el libera fonto al ajna algebro en la bildo de $J$ identiĝas, sub la du liberaj adjunktoj, kun la idento de la komuna mapa spaco de portantoj.

Fine $J$ konservas geometriajn realigojn ĉe ĉiu stadio. En ambaŭ monadecaj kategorioj ĉiu algebro estas la realigo de sia simpleca libera bara rezolucio. Post forgeso la aŭgmentita rezolucio havas la kroman degeneron el la unuo de la libera adjunkto, do ĝia realigo estas la origina portanto. La forgesa funktoro reflektas ekvivalentojn kaj konservas realigojn. Kompari mapajn spacojn el tiu rezolucio pruvas plenan fidelecon de $J$ per la kalkulo kun libera fonto. Ĉiu libera objekto de $cal(L)$ estas en ĝia bildo, kaj simpleca diagramo en la plena esenca bildo povas esti levita laŭ plene fidela funktoro. La sama bara rezolucio en $cal(L)$ kaj konservado de ĝia realigo tiam donas esencan surĵetecon. $square$
