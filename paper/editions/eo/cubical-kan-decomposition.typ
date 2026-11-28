#import "../../math/notation.typ": kan, tr

#let dkan = math.op("dcomp")

== Malkompono de Kan-kompono kaj komparo de la elektoj <cubical-kan-decomposition>

Coquand, Huber kaj Mörtberg konstruas heterogenan komponon el transporto kaj homogena kompono. Se tiuj du operacioj mem devenas el la origina CCHM-kompono, la rekonstruita operacio havas la saman plenfacan leĝon. Voja komparo kaj la juĝa ekvacio bezonata por transporti normaliĝon estas apartaj asertoj. @cchm @coquand-huber-mortberg-hits

=== Kompono rekonstruita ene de CCHM

Se sur $chi$ la tiplinio $A$ estas laŭ la tuta dimensio juĝe egala al $A(0)$, metu $tr_(chi)^i(A,a_0)=kan^(i) A[chi mapsto a_0]a_0$. Tiu tipoegaleco tipigas la konstantan flankon, kaj la plenfaca leĝo donas $a_0$ sur $chi$. En konstanta tipo metu $h_B^i[phi mapsto v]b_0=kan^(i) B[phi mapsto v]b_0$.

Por $b:A(r)$ uzu freŝan $j$ kaj metu $F_A(r,b)=tr_((r=1))^j(A[i:=r or j],b)$. La linio iras de $A(r)$ al $A(1)$ kaj estas konstanta kiam $r=1$. Sur tiu plena faco $F_A(1,b) equiv b$. La rekonstruo estas
$ dkan^i A[phi mapsto u]a_0 = h_(A(1))^i [phi mapsto F_A(i,u(i))] F_A(0,a_0). $
La nova kesto estas en $A(1)$. La ekvacio $u(0) equiv a_0$ kaj unuformeco de transporto donas kongruon ĉe la komenco. Sur plena ekstera faco oni ricevas $F_A(1,u(1)) equiv u(1)$. La operacio komutas kun levitaj anstataŭigoj sen ĝenerala regulareca leĝo. @coquand-huber-mortberg-hits

*Propono.* En $B:cal(U),a:B$, la origina kompono en konstanta $B$ kun malplena flanko estas juĝe malsama kaj de sia rekonstruo kaj de $a$.

*Pruvo.* En la CCHM-modelo de kubaj antaŭfaskoj, prenu $D={0,1,2}$ kaj $V(K)$ la funkciojn de la verticoj de $K$ al $D$. Restrikto antaŭkunmetas sur verticoj. En konstanta $V$, ĉe vertico kiu plenigas la eksteran facon, la kompono redonas la donitan supran flankvaloron. Alie ĝi pliigas la startvaloron module tri. Post kuba anstataŭigo la elekto dependas de la sama kunmetita vertico. Sur plena faco ĉiuj verticoj uzas la supran flankon. Laŭ CCHM Difinoj 13 kaj 18, $V$ kun ĉi tiu elektita kompono havas kodon en la universo. @cchm

La cirklo en la plena signaturo estas la malgranda interne komenca cirkla algebro el la Proponoj 6–7 de Coquand, Huber kaj Mörtberg, kun punkto, buklo kun finpunktoj, kaj unuforma homogena kompono. Ĝia dependa elimino uzas la montratan komponon laŭ la cirkla plenigaĵo. La unua projekcio estas la cirkla kompono kaj la dua donas la ĉi tiean komputregulon. La interna konstruo estas stabila en arbitraj kuntekstoj. La kodo de tiu cirklo en la universo ne ŝanĝas la elekton sur $V$. La aliaj reguloj havas la originan antaŭfaskan interpreton. @coquand-huber-mortberg-hits @cchm

Interpretu $B$ per tiu $V$-kodo kaj $a$ per nulo ĉe la fina kubo. La origina malplenflanka kompono redonas $1$. En la rekonstruo $F_B(0,a)$ ankaŭ redonas $1$ ĉar $(0=1)$ estas malplena, kaj la posta homogena kompono redonas $2$. Soneco de juĝa egaleco malpermesas egaligi $1$ kun $2$ aŭ $0$. Sur propra nenula faco $(k=0)$ kun konstanta flanko $a$ la komponaĵoj ankaŭ malsamas. La restrikto ĉe $k=1$ observas la saman duon de malplenflankaj komputoj per unuformeco. $square$

=== Relativaj vojoj kaj kongruaj elektoj

Plenigu la saman kestan datumaron per ambaŭ operacioj uzante la konektan formulon de @cubical-calculus. Nomu la plenigaĵojn $v_0(i),v_1(i)$. La pleniga leĝo uzas nur plenfacan komputon kaj konektajn ekvaciojn. Ĉe la supra fino la aldonita malsupra faco fariĝas nula. Sur la subteno la origina flanko estas reakirebla per branĉa komputo kaj lokeco. Por freŝa $k$ uzu
$ kan^(i) A[phi mapsto u,(k=0) mapsto v_0,(k=1) mapsto v_1]a_0. $
La novaj flankoj kongruas kun la origina flanko per la plenigaj leĝoj, kaj ilia interkovro estas malplena. Ĉiuj startoj estas $a_0$. La du finpunktoj estas la du rezultoj, kaj la vojo estas konstanta je $u(1)$ sur $phi$. Levita anstataŭigo donas naturecon. @cchm

La konstruo ankaŭ etendas partajn elektojn de kompono por fiksa dependa familio. Donu bazan elekton kaj partan elekton sur origina parametra faco $theta$. Ĉe parametra linio $gamma$ aldonu flankon sur $delta=forall i . theta[gamma]$ per plenigo laŭ la parta elekto. Tiu faco certigas, ke la tuta linio estas en ĝia domajno. La du flankoj kongruas kaj havas komunan starton. Komponu per la baza elekto, kiu redonas ekzakte la partan komponon sur $delta$. La kvantora leĝo de @cubical-interval-adjoints donas unuformecon. Preskribi du elektojn ĉe kontraŭaj finpunktoj de freŝa dimensio donas vojon inter la elektoj mem. Tia kohero ne estas juĝa egaleco, kaj la kontraŭmodelo blokas la rektan transporton de normaliĝo el malkomponita signaturo.
