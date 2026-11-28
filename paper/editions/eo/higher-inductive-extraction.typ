== Eltiro de induktaj reguloj el kubaj ĉeldeklaroj <hit-cubical-extraction>

Ni generas la tipon de ĉiu metodo kaj ĝiajn komputekvaciojn el ordigita konstruilaro. Cavallo kaj Harper donas rilatan lingvon de indeksitaj konstruiloj en kartezia teorio. Ĉi tie ni uzas komponon de CCHM en varia tipo-familio, ankaŭ kiam la indekso varias laŭ la kompona dimensio. @cavallo-harper-cubical-hits @cchm

=== Deklaroj kaj randaj esprimoj

Fiksu eksteran indeksotipon $I$ en la parametra kunteksto kaj aldonu familion $H(x)$ super $x:I$, kun primitiva kompono laŭ ĝiaj linioj. La indekso de skatolo povas esti $x(i)$. Kompono havas la ordinaran leĝon de plena ekstera faco kaj la anstataŭigan leĝon. La plenigo heredas la tri juĝajn randajn leĝojn de CCHM. Ni ne aldonas kalkulon por konstanta indekso aŭ konstanta tiplinio.

Deklaro havas eksteran teleskopon, rekursiajn kampojn, finitajn dimensiajn ligilojn, rezultan indekson $a:I$ kaj finitajn randajn klaŭzojn. Rekursiaj formoj estas $H(b)$ kaj $Pi_(z:B) R$. La datumoj $a,b,B$ en deklaro estas eksteraj, do ili rajtas uzi la dimensiojn kaj la pli fruan teorion sed ne la novan familion aŭ rekursian kampon. La anstataŭigitaj eksteraj argumentoj en instanco estas donitaj termoj. Ĉiu klaŭzo donas facon kaj termon de la rezulttipo sur tiu faco. Nur la rando kun preskribitaj ekvacioj devas esti kovrita.

Randaj esprimoj uzas rekursiajn variablojn, abstraktadon kaj aplikon en iliaj formoj, pli fruajn konstruilojn kun randaj argumentoj, sistemojn kaj komponon ĉe la foliaj tipoj. La lingvo ankaŭ esprimas kongruon de la flanko kaj la starto. La enigo enhavas derivaĵojn de tipado kaj de egalecon sur interkovroj. La generatoroj estas kongrueco, ekvivalentrilato kaj anstataŭigo, eksteraj egalecoj, funkciaj $beta eta$ por la rekursiaj formoj, randaj ekvacioj de pli fruaj konstruiloj, sistemoj kaj lokeco, kaj plenfaca kompono. La aktuala konstruilo ne estas disponebla en sia propra rando. La eltiro uzas tiujn kontrolitajn derivaĵojn sen antaŭsupozi decidopovon de ĉiu juĝa egaleco de la gastiga teorio. @cchm

=== Dependa levo de rando

Por motivo $M(x,h)$, la aldona datumaro de $p:H(b)$ havas tipon $M(b,p)$. Ĉe $Pi_(z:B) R$ ĝi havas la produtan tipon de la aldona datumaro de $p(z)$. La metodo $m_c$ estas termo de la motivo ĉe la konstruita termino kun la originalaj kaj aldonaj kampoj. Sur ĉiu deklarita faco ĝi egalas al la levo de la randa esprimo. La dimensioj de la metodo restas ligitaj dimensioj.

- Levu rekursian variablon al ĝia aldona kampo. Levu abstraktadon kaj aplikon uzante la saman eksteran argumenton.
- Ĉe pli frua konstruilo apliku ĝian metodon al la originalaj argumentoj kaj iliaj levoj. Por sistemo, levu ĉiun branĉon, konvertu la motivon per la sistemelekto kaj uzu la levitajn interkovrajn egalecojn.
- Ĉe kompono laŭ $H(b(i))$ uzu la originan plenigon $v(i)$. Komponu en $M(b(i),v(i))$ la levitajn flankon kaj starton. La randaj leĝoj de la plenigo tipas ilin, kaj la levo de la donita kongruo identigas ilin ĉe la malsupra fino. La supra fino estas la origina kompono.

*Lemo.* La levo konservas la randajn ekvaciojn kaj komutas kun miksita anstataŭigo. Ĝi ankaŭ komutas kun enmeto de randaj esprimoj anstataŭ rekursiaj kampoj, se la aldonaj kampoj samtempe ricevas iliajn levojn. Tiel oni generas metodojn en konstruila ordo sen la nova eliminilo.

*Pruvo.* La $beta eta$-ekvacioj restas tiaj ĉe la aldonaj produktoj. Randa egaleco de pli frua konstruilo iĝas la preskribita rando de ĝia metodo. Plenfaca sistemo kaj kompono respektive donas branĉon kaj plenfacan komponon en la motivo. Lokeco uzas la saman kovron, ankaŭ la malplenan. Kongrueco uzas egalecojn de la originaj kaj levitaj argumentoj kun la dependaj konvertoj. La anstataŭiga indukto uzas samtempan enmeton de rekursiaj argumentoj kaj iliaj levoj, kaj levas miksitajn anstataŭigojn tra la tri specoj de ligiloj. La faca retrotiraĵo donas la komunajn sistemajn limigojn. Natureco de plenigo kaj kompono donas la komponan kazon. $square$

=== Generitaj reguloj kaj strikta komparo

Kun motivo kaj metodoj $D$, la eliminilo $E_D(a,h)$ sur konstruilo uzas la metodon kun la originaj kaj komputitaj aldonaj kampoj. Ĉe folio la aldono estas la elimino de la rekursia kampo. Ĉe produkto ĝi estas la abstraktita punkta elimino. Por kompono la regulo uzas la originan plenigon en la motivo kun la eliminoj de la originaj flanko kaj starto. Oni ne denove eliminas la plenigon. Lokeco donas la branĉan eliminon de sistemo.

*Teoremo.* Ĉiu kontrolita deklarolisto en la priskribita lingvo generas tipitajn regulojn stabilajn sub miksita anstataŭigo. Konstruila kalkulo juĝe akordas kun ĉiu aktivigita rando, kaj elimino de plenfaca kompono kun ĝia plenfaca kalkulo. La generitaj terma kaj eksplicit-tranĉa signaturoj havas izomorfajn kategoriojn de striktaj modeloj super la komuna gastiga teorio.

*Pruvo.* Induktu sur randa esprimo kun la rekursiaj eliminoj kiel aldonaj datumoj. Ĝia elimino egalas al ĝia levo. Pli frua konstruilo uzas sian jam generitan komputon, kompono uzas la supre donitan formulon kaj la flankajn induktajn hipotezojn, kaj sistemo uzas lokecon. Do sur ĉiu aktivigita faco la rando de la metodo egalas al la elimino de la origina rando. La lemo donas kongruon sur interkovroj. Por plenfaca kompono ankaŭ la kompono en la motivo elektas la eliminon de la supra flanko. Sur sekventoj metu kapon super la lasta hipotezo $H(a)$ kaj apliku ĝin per tranĉo kun la sekcio de la ĉeftermo. La generita komputo kompilas al la samtipa apuda tranĉekvacio kaj interŝanĝas kun miksitaj levoj. Legado de kapo ĉe la ĝenerala lasta variablo kaj skribado de elimino per ĝia tranĉo estas inverse striktaj laŭ la komponantaj leĝoj de @hit-binding-rules. $square$ @cchm

Ekzemple ĉe indekso $a$ kaj rekursia argumento $x:H(a)$, unue deklaru buklon $l(a,x;r)$ kun ambaŭ finpunktoj $x$. Kvadrato $s(a,x;r,t)$ povas havi $l(a,x;t)$ ĉe ambaŭ $r$-facoj kaj $x$ ĉe ambaŭ $t$-facoj. La metodo uzas la levitan buklan metodon kun $x,x^*$ kaj la levitan valoron $x^*$ en la ceteraj facoj. La ekzisto de modeloj por aliaj ĉellingvoj kaj eltiro el arbitraj senlimaj deklaroj restas apartaj. Tiuj ĉi juĝaj egalecoj sur interkovroj ne pruvas kunfluecon de la kruda redukto de @cubical-directed-reduction.
