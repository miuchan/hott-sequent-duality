#import "../../math/notation.typ": Sect

== Rektigo de ekvacioj sur eligoj de konstruiloj <hit-output-law-rectification>

Uzu iun el la kubaj modeloj de @hit-composition-model-slices. Fiksu komputitan prefikson kaj la tutan enigan antaŭfaskon $A$ de ĉelo. Estu $F arrow A$ la preskribita eniga limo kun donita metodo $d_F$ tie. Estu $C arrow A$ la vizaĝo sur kiu la eliga leĝo estas trudita, kaj metu $D=F inter C$. Ĉi tiuj inkluzivoj estas originaj vizaĝoj. La argumento validas ankaŭ por monomorfioj en la testa modelo. Ĉiuj subaj fibradoj estas laŭvortaj modelfibradoj, do la eksteraj bazoj povas esti nefibrantaj.

Uzu relativan eligan fibradon $Y arrow A$ por la tuta metodo. Super $C$ provizu observon $m:Y|_C arrow T$ kiu estas modelfibrado, mapon $j:R arrow T$ kaj fibradojn $R arrow C$ kaj $T arrow C$. Strikta leĝo por metodo $d$ konsistas el $r:C arrow R$ kun $m(d|_C)=j r$ super $C$. La preskribita leĝo sur $D$ estas sekcio $r_D$ kun $m(d_F|_D)=j r_D$. Kohera leĝo en efektivaj kubaj datumoj uzas $r$ etendantan $r_D$ kaj linion $gamma$ super $C$ de $m(d|_C)$ al $j r$, konstantan sur $D$. La priskribo inkluzivas egalecon de du observoj prenante produkton super $C$ por $T$ kaj la diagonalon por $j$. En tiu kazo la postulata fibrado estas ilia kuna observo.

*Teoremo.* Ĉiu tia kohera leĝo havas striktan reprezentanton kun la samaj prefikso, limaj datumoj kaj leĝa sekcio $r$. La ŝanĝo de metodo estas efektiva kuba linio, konstanta sur $F$, kiu portas la precizigitan leĝan linion al la konstanta leĝo ĉe la strikta fino. Aldone, la striktaj elektoj de metodo kaj leĝa sekcio prezentas la tutan derivitan spacon de koheraj elektoj ĉe ĉi tiu prefikso kun la preskribita limo.

*Pruvo.* Por fibrado $U arrow A$ kaj preskribita sekcio sur $F$, skribu $Sect_F(A,U)$ por la kuba antaŭfasko de parametraj sekcioj kun tiu limo fiksita konstante. Ĝi estas la fibro ĉe la preskribita sekcio de la restrikto inter eksteraj mapaj antaŭfaskoj. La kalkulo per tranĉaĵoj kaj eksponaj anguloj de @hit-indexed-coherent-models igas ĝin fibranta kaj komputas ĝian derivitan sekcian spacon prenante derivitajn mapojn el la fina objekto. Uzu analogan skribon por $D arrow C$. La observo induktas
$
  Sect_F(A,Y) arrow Sect_D(C,T).
$
Tiu mapo estas fibrado. Por kontroli tion prenu eksteran trivialan kofibradon $K arrow L$ kaj levan problemon. Sur $C times L$ levu la preskribitan celon en $T$ tra $m$, komencante de la jam donita mapo sur $C times K$ kaj la fiksa valoro sur $D times L$. La inkluzivo de tiu kunigo estas la antaŭenpuŝa produto de $D arrow C$ kun $K arrow L$, do ĝi estas triviala. La rezulta levo sur $C times L$, la donita sekcio sur $A times K$ kaj la fiksa valoro sur $F times L$ kongruas sur interkovroj. Ilia kunigo inkludiĝas en $A times L$ per la antaŭenpuŝa produto de $F union C arrow A$ kun $K arrow L$. Levu laŭ $Y arrow A$. Ĉiuj levoj konservas la parametron kaj eligan indekson en siaj precizigitaj fibroj.

La antaŭfasko de striktaj elektoj estas la retiriĝo
$
  Sect_F(A,Y) times_(Sect_D(C,T)) Sect_D(C,R).
$
La maldekstra mapo estas fibrado kaj ĉiuj tri antaŭfaskoj estas fibrantaj, do la strikta retiriĝo komputas la homotopian retiriĝon. Derivitaj mapoj el la fina objekto konservas ĝin kaj donas la asertitan spacon de koheraj elektoj. Aparte la komparo konservas ĝiajn pli altajn vojojn kaj la preskribitajn datumojn sur ambaŭ vizaĝoj.

Por la efektiva linio prenu la ĵus uzitan levan problemon ĉe la nula finpunkta inkluzivo $1 arrow I_c$, kun preskribita celo $gamma$. La levita metoda familio $d_t$ komenciĝas ĉe $d$, restas fiksa sur $F$ kaj kontentigas $m(d_t|_C)=gamma(t)$. Ĝia supra fino kontentigas laŭvorte $m(d_1|_C)=j r$. Konservu $r$ fiksa kaj prenu kiel leĝan linion ĉe parametro $t$ la linion
$
  u mapsto gamma(t or u).
$
Ĝi iras de la nova observo ĉe $t$ al $j r$, estas konstanta sur $D$, estas la preskribita leĝo ĉe $t=0$ kaj estas konstanta ĉe $t=1$. La konstruo komparas do la preskribitan atestanton kaj ĝiajn finpunktojn. En la egaleca kazo oni povas parigi vojon de la dua observo al la unua kun la konstanta unua observo. Tiam la levo retenas tiun unuan observon ekzakte sur $C$. $square$

*Korolario (komparo super montrita bazo).* Supozu ke la supraj datumoj devenas de kontrolitaj naturaj kampoj en montrita konstruila signaturo. Taksu ilin poente sur sendependaj potencoj kiel en @hit-computed-display-fibrations. Laborante super baza algebro $H$, prenu la relativajn fibrojn super ĝiaj fiksaj metodoj kaj leĝa sekcio. Postulu ke la projekciita leĝa atestanto estu konstanta ĉe la strikta baza leĝo. Ekzemple, en kvadrato de montritaj kaj bazaj eligoj, la levita komparo $Y|_C arrow Y_H|_C times_(T_H) T$ provizas la bezonatan fibradon de la observo post retiriĝo laŭ la preskribita baza metodo kaj ĝia observo. La bazaj prezentaĵoj en ĉi tiu esprimo estas reindeksitaj laŭ la projekciita eniga mapo.

La du montritaj algebroj kun la leĝo reprezentata per deklarita vojo, unu kun la donita vojo kaj unu kun la strikta ekvacio kaj konstanta vojo, estas kunigitaj per strikta acikla spano super $H$. Metu la tutan metodan linion kaj ĝian leĝan linion sur la relativan intervalpotencon de la fiksaj portantoj, taksante la komputitajn kampojn kaj iliajn limojn ĉe la sama parametro. La projekcio al $H$ restas konstanta per la relativa levo kaj la konstanta projekciita leĝo. La finpunktaj mapoj estas striktaj aciklaj kongruigaj fibradoj per @hit-displayed-telescope-rectification. Sekve la spano transportas derivitajn sekciojn super $H$, inkluzive la fibrojn super la fiksa prefikso, kaj konservas la preskribitajn limajn ekvaciojn. Ĝi estas komparo en la signaturo kun la deklarita vojo. Pli postaj ordinaraj ĉeloj povas esti transportataj kiam ili kontentigas la hipotezojn pri levo de moviĝanta familio de tiu teoremo.

*Ekzemplo (finpunktaj kaj limaj identigoj).* Por fibranta prezentaĵo $Z arrow C$ kaj fiksa ekstera kofibrado $S arrow K$, restrikto de la fibraj potencoj $Z^K arrow Z^S$ estas fibrado per la ekspona angulo. Ekstera mapo $S arrow L$ provizas $j:Z^L arrow Z^S$. Tiuj potencoj estas fibrantaj kaj la strikta leĝo diras ke la observita limo faktoras tra la precizigitaj identigoj. Aparte $K=I_c$, $S=partial I_c$ kaj $L=1$ igas vojan eligon kun koheraj egalaj finpunktoj efektiva maŝo, konservante la preskribitajn enigajn vizaĝojn.

Sendependa fibranteco de la du observoj ne sufiĉas por kuna fibranteco. Prenu $A=C=1$, $F=0$ kaj $Y=Z=V(2)$ de @hit-motive-matching-obstruction, kun la idento kaj bitokomplemento kiel la du observoj. Ambaŭ estas striktaj izomorfioj por la komencokonserva komponado. Ĉe la nula etikedo estas linio de la dua observo al la unua, precizigita per siaj du verticaj etikedoj. La paro de tiu linio kun la konstanta nula observo donas levan problemon por $Y arrow Z times Z$ ĉe la nula intervalfino. Levo devus finiĝi ĉe bito egala al sia komplemento. Tia vertico ne ekzistas. Do la precizigita kohera leĝo ekzistas sen strikta elekto, eĉ kun malplena preskribita eniga limo.
