== Komparaj levoj por diagramoj de variantaj arioj <hit-diagrammatic-comparison-lifts>

Laboru en la original-flanka modelo. Estu $J$ malgranda rekta kategorio kun ordaj gradoj strikte kreskantaj laŭ ĉiu neidenta sago. Estu $C arrow A$ diagramo de arioj kaj iliaj preskribitaj subobjektoj. Skribu $L_j$ por la kolimo laŭ la neidentaj sagoj en $j$. Por $n>=1$, metu $T=I_c^n$ kaj skribu $b_n:partial T arrow T$ por ĝia limo. La datumoj de komparo ĉe $j$ estas donitaj sur
$
  H_j=(C_j times T) union_(C_j times partial T) (A_j times partial T),
  quad Y_j=A_j times T.
$
Donu indicon $Y_j arrow D_j$ kaj preskribitan valoron $H_j arrow E_j$ super ĝi, ambaŭ naturaj en $j$. Ĉi tie $p:E arrow D$ estas diagramo de elirfamilioj. La indico kaj la fibra elirfamilio povas varii kun $j$. Skribu
$
  lambda_j:C_j union_(L_j C) L_j A arrow A_j
$
por la relativa almeta mapo. La almeta kolimo enhavas ĉiujn enirantajn sagojn kaj iliajn komponajn rilatojn.

*Teoremo.* Ĉiuj $lambda_j square b_n$ estas trivialaj kofibriĝoj ĝuste kiam ĉiu natura komparpeto leviĝas kontraŭ ĉiu objektnivela fibriĝo $E arrow D$. La sama kondiĉo permesas sendependan parametron $K$ kaj ĉian kongruan tutan komparon preskribitan sur origina flanko $F subset K$. Por fiksitaj datumoj la antaŭfasko de naturaj kompletigoj estas fibriĝa kaj malforte kuntirebla. Se la elirmapoj havas elektitajn komponaĵojn kaj iliaj transiroj konservas ilin, fiksitaj atestoj ĉe la almetoj donas elektitan levoperacion. Ĝi estas natura en striktaj mapoj de elirdiagramoj kaj en ŝanĝoj de $(K,F)$ kiuj tiras la original-flankan klasifikilon. La kriterio por $n=1$ implicas tiujn en ĉiuj pli altaj dimensioj. Por dimensio nulo uzu la mapojn $lambda_j$ mem.

=== La almeta kalkulo

La sekvaj relativaj alligaĵoj kaj faktorigo estas la rekta kazo de la teorio de Reedy. @riehl-verity-reedy

Produkto kun $T$ kaj kun $partial T$ konservas kolimojn. Vastigo de la almeta elpuŝo por $H arrow Y$ do identigas ĝian relativan almetan mapon ĉe $j$ kun $lambda_j square b_n$. Ĝia fonto kunligas $H_j$ kun $L_j A times T$ laŭ $L_j H$. La enirantaj metodoj identiĝas sur la pli fruaj preskribitaj datumoj kaj ĉiuj iliaj preskribitaj limflankoj, kio donas la puŝkvadratan produkton. Supozu la almetojn trivialaj. Elektinte la levojn ĉe ĉiuj pli malaltaj gradoj, iliaj transiraj bildoj donas mapon sur $L_j Y$ al $E_j$, kongruan kun la preskribita mapo sur $H_j$. Levu de ilia elpuŝo ĉe $j$. Ĉe limo uzu ĉiujn antaŭe elektitajn valorojn. La diagonalo estas natura, ĉar la fonto de ĉiu paŝo enhavas la bildojn de ĉiuj enirantaj sagoj.

Inverse, faktorizu ajnan mapon de diagramoj $h:H arrow Y$ en kreskanta ordo de grado kiel $H arrow Z arrow Y$. Ĉe $j$ faktorizu $H_j union_(L_j H) L_j Z arrow Y_j$ kiel trivialan kofibriĝon sekvatan de fibriĝo kaj uzu la mezan objekton kiel $Z_j$. Tiel $Z arrow Y$ estas objektnivela fibriĝo kaj la relativaj almetoj de $H arrow Z$ estas trivialaj. Levo de $h$ kontraŭ $Z arrow Y$ en tiu kvadrato faras $h$ retiraĵo de $H arrow Z$. Relativa almeto sendas tiun retiraĵon al retiraĵo ĉe ĉiu $j$. Tio pruvas neceson por la testo kontraŭ ĉiuj ordinaraj objektnivelaj fibriĝoj.

=== Elektado de levoj kun preskribitaj parametraj flankoj

Estu $a:F arrow K$ sendependa origina flanko. Kun parametro $K$ kaj preskribita etendo sur $F$ la sama paŝo uzas la eksponentan angulon de $p_j$ kontraŭ $a$. La angulo havas elektitan komponaĵon. Ĉe ĉiu efektiva argumento de $K$ uzu la komponaĵon de $p_j$ kaj aldonu la klasifikan flankon de $F$ ĉe tiu argumento al la donita ekstera flanko. Sur la aldonita flanko uzu la preskribitan eliron en $E_j$. La flankoj akordas laŭ la angulaj ekvacioj kaj la plenflanka regulo konservas la ekzaktan limigon. Do la elekto komutas kun parametra ŝanĝo tiranta la original-flankan klasifikilon de $F$, inkluzive la malplenan preskribon, kaj kun ĉiu elirmapo konservanta la elektitan komponaĵon. @hit-composition-model-slices

Por ĉiu $lambda_j square b_n$ elektu unufoje la retiraĵan ateston de @hit-relative-comparison-corners. Uzu ĝin kontraŭ la eksponentaj anguloj kun iliaj elektitaj dekstraj strukturoj. La almeta formo fiksas la ateston, kiu reuziĝas ĉe ĉiu parametro. Indukto laŭ la enirantaj mapoj donas la naturecon de la elektita familio de diagonaloj. Por fiksita peto la relativa etendo kontraŭ ĉiuj tiaj $F arrow K$ estas la testo de triviala fibriĝo por la antaŭfasko de ĝiaj naturaj kompletigoj. La pli altaj dimensioj sekvas el $b_n=b_1 square dots.h square b_1$ kaj stabileco de trivialaj kofibriĝoj sub elpuŝa produkto kun kofibriĝo. Por $n=0$ la preskribita parto estas $C$, kio donas la asertitajn almetojn. $square$

=== Komenceco ĉe pligrandigo de metoddiagramo

Fiksu la arian diagramon kaj la relativajn almetojn en dimensio nulo. Strikta prefiksa modelo $X$ liveru elirdiagramojn $E_X arrow D_X$, la indicon sur $A$ kaj la preskribitajn metodojn sur $C$. Supozu, ke tiuj datumoj estas strikte naturaj en prefiksaj mapoj, komutas kun sendependaj potencoj kaj uzas punkte elektitajn komponaĵojn en tiuj potencoj. Prenu kiel malfortajn ekvivalentojn tiujn de la prefiksaj portantoj. Se ĉiuj $lambda_j$ estas trivialaj kofibriĝoj, forgeso de la libere pligrandigitaj metodoj induktas ekvivalenton de lokalizoj. Homotopie komenca prefikso tial donas homotopie komencan modelon kun la pligrandigitaj metodoj.

La elektitaj levoj en dimensio nulo etendas la metodojn per strikta funktoro, dekstra inverso de forgeso. Por ĉiu pligrandigita modelo apliku la elektitajn unudimensiajn levojn inter ĝiaj metodoj kaj la elektitaj etendoj el la prefikso. La tuta diagramo de preskribitaj metodoj restas konstanta. La evalua leĝo konvertas tiun naturan vojon en pligrandigitajn metodojn sur la sendependa intervalpotenco de la prefikso. Ambaŭ finpunktaj mapoj estas striktaj kaj malfortaj sur portantoj, ĉar ili inversigas la malfortan ekvivalenton de konstantaj vojoj. La vojkonstruo estas natura en la pligrandigitaj modeloj, do elektita etendo post forgeso fariĝas la idento en la lokalizo. Se la prezento postulas la distingitan etendon, la du striktaj funktoroj estas inversaj antaŭ lokalizo kaj transportas ankaŭ ordinaran komencan prefikson. @hit-dependent-mark-replacement

=== Ŝanĝo de la ekstera bazo

Supozu la diagramon de arioj super $B$. Tiro al $B'$ komutas kun almetaj kolimoj kaj kun produkto per sendependa parametro, ĉar tiro inter tranĉkategorioj de antaŭfaskoj konservas kolimojn kaj finiajn limojn. Se $B' arrow B$ estas fibriĝo, la tiritaj komparaj almetoj estas trivialaj kofibriĝoj laŭ Frobenius aplikata al iliaj celdomajnoj. Ankaŭ ekzistas kriterio por ajna bazŝanĝo en dimensio nulo kaj sekve en ĉiuj dimensioj. Se ĉiu $lambda_j$ estas triviala kofibriĝo *inter fibraj objektoj en la tranĉkategorio super $B$*, ĉiu tiro restas malforta, ĉar tiro estas dekstra Quillen-funktoro inter la laŭliteraj tranĉkategorioj kaj konservas malfortajn ekvivalentojn inter iliaj fibraj objektoj. Original-facaj kofibriĝoj ankaŭ konserviĝas sub tiro, do la novaj $lambda_j$ restas trivialaj. @gambino-sattler-frobenius @hovey-model-categories

Ajna bazŝanĝo povas malsukcesi eĉ kun unu objekto. Prenu $B=A=I_c$ kaj $C=(s=0)$. La malsupra finpunkta inkludo estas triviala. Ĉe $(s=1)$ la tirita paro estas la malplena inkludo en punkton, kun kompara angulo $partial I_c arrow I_c$. Donu malsamajn finpunktojn en la konstanta duelementa antaŭfasko. Ĝia elektita komponaĵo redonas la ĉapon, ĉar ĉiu kongrua flanko estas konstanta laŭ la kompona dimensio. La finpunktoj ne etendiĝas al linio en tiu eliro.

Por ekzemplo kun transiroj, prenu sinsekvajn ariojn $I_t$ kaj $I_t times I_s$ kun transiro la malsupra flanko $s=0$. Marku $t=0$ en ambaŭ. La almetoj estas la malsupra punkto de la unua linio kaj la kunaĵo de $s=0$ kun $t=0$ en la kvadrato. Ambaŭ estas originalaj malfermkestaj inkluzivoj kaj trapasas ĉiun pozitiv-dimensian teston. Metu $D_0=1$, $D_1=I_s$ kaj elektu nulon por $D_0 arrow D_1$. Prenu $E_0=V$ kaj $E_1=I_s times V times W$, kie $V,W$ estas antaŭfaskoj de verticaj etikedoj de nemalplenaj aroj kaj la komponaĵoj konservas la ĉapon ekster la flanko. Sendu $v$ al $(0,v,w_0)$ por konstanta etikedo $w_0$, konservante komponaĵon. La dua rezultindico estas $s$, kiu varias laŭ la pligrandigita ario. La teoremo plenigas ĉiun kongruan komparon, konservante la tutan komparon de la unua linio ĉe transiro, ambaŭ finpunktajn preskribojn kaj la markitan eĝon en la dua ario.
