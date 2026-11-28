== Bazŝanĝo kaj rafinado de deveno <hit-descent-base-change>

=== Kartezia parametra ŝanĝo

Estu $v:B' arrow B$ punkte surĵeta unuforma fibrado kaj $k:C arrow B$ ajna mapo de kubaj antaŭfaskoj. Metu $C'=C times_B B'$ kun projekcioj $w:C' arrow C$ kaj $j:C' arrow B'$. La retroirita kovro $w$ estas ankaŭ punkte surĵeta unuforma fibrado.

Uzu kontrolitan signaturon ĉe $B$ kaj kontrolitan laŭvortan reindeksadon ĉe $C$. Ĝiaj aritoj uzas la retroiritajn eksterajn kaj rekursiajn ampleksdatumojn. En ĉiu randa esprimo kaj ties tipaj kaj egalecaj derivaĵoj, projekcio al $B$ redonas la originajn datumojn. Precipe kesto ĉe $C$ uzas sian faktan linion en $C$, kies $k$-bildo estas la linio de la responda malnova kesto. Ni ne supozas linilevojn laŭ $k$. La sama kondiĉo validas por kalkuloj de rezultindeksoj de dependaj specosistemoj.

*Teoremo.* Por algebro $E$ kun devenaj datumoj laŭ $v$, retrotiro laŭ $j$ kun sia induktita deveno laŭ $w$ havas la naturan striktan algebran izomorfion
$ Q_w(j^* E) ≅ k^* Q_v(E). $

*Pruvo.* Ĉe punkto $(c,b')$ de $C'$ la portanto estas la fibro $E_(b')$. La identigo inter du levoj de $c$ estas la malnova identigo inter iliaj $B'$-koordinatoj. Ĝi konservas la elektitan komponon per projekcio de la linioj al $B'$. Kesto por $j^* E$ komponiĝas en $E$ laŭ la projekciita linio kaj parigas la rezulton kun sia preskribita $C'$-punkto.

La mapo ĉe la kvociento estas
$ [(c,b'),x] mapsto (c,[b',x]). $
Ĉe fiksa $c$ la $w$-levoj de $c$ estas bijekciaj al la $v$-levoj de $k(c)$, kun la samaj ekvivalentorilatoj sur reprezentantaj paroj. Tiel la mapo estas natura bijekcio. Por kontroli la elektitan komponon, estu $ell$ la baza linio de kesto en $C$. Levu $k ell$ al linio $ell'$ en $B'$. La paro $(ell,ell')$ estas levo de $ell$ en $C'$. Ĉe ambaŭ flankoj de la komparo, la inversaj koordinatoj de la komenco kaj flanko estas tiuj laŭ $ell'$ en $E$, ankaŭ ĉe ĉiu flanka limigo. Do ambaŭ kalkuloj prenas la klason de la sama komponrezulto en $E$. Tio validas por ĉiu fakta $C$-linio sen egali sendepende elektitajn levojn.

Por konstruiloj la projekciitaj aritdatumoj sendas la koordinatajn familiojn ĉe punkto de $C$ en ĝia amplekso al la familioj ĉe ĝia $B$-bildo. La koncernaj $C'$-levoj estas ĝuste la $B'$-koordinatoj parigitaj kun la donita $C$-punkto. Uzu tion ĉe ĉiu ĝeneraligita argumento de ekstera ligilo. La identigo komutas kun antaŭkunmeto kaj devenaj ŝanĝoj de levo, do ĝi identigas la tutajn dependajn argumentfamiliojn. La ago de $E$ ĉe la projekciita rezultlevo donas la retroiritan konstruilon. Ĝiaj randaj ekvacioj sekvas per indukto pri la laŭvorta reindeksado. La kesta paŝo uzas la supran parigitan levon kaj la paŝo por antaŭa konstruilo uzas la saman projekciitan agon en ĝia amplekso. Koordinatoj en la antaŭaj specoj ankaŭ donas konservon de rezultindeksoj kaj projekciaj ekvacioj. Preni klasojn antaŭ aŭ post la konstruilo do donas la saman valoron, kaj la bijekcio estas strikta algebra izomorfio. $square$

Se unuforma fibrado havas punktan bildon $U$, la bildo de ĝia retrotiro estas $C times_B U$ kiel subantaŭfasko de $C$. Ĉe ĉiu kubo ambaŭ membrokondiĉoj petas levon de $k(c)$ al $B'$. Por signaturo kun la subtenaj ampleksoj de @hit-effective-descent la sama komparo validas post limigo de la kvadrato al tiuj bildoj. La kondiĉo certigas ke la malnovaj aritoj kaj randaj kalkuloj restas difinitaj tie.

=== Ŝanĝo de kovro

Estu $v_1:B_1 arrow B$ kaj $v_2:B_2 arrow B$ punkte surĵetaj unuformaj fibradoj. Rafinado estas mapo $r:B_2 arrow B_1$ super $B$. La mapo $r$ mem povas esti ajna. Por algebro $E$ kun deveno laŭ $v_1$, retiru ĝiajn portanton kaj elektitan komponon laŭ $r$. Ŝanĝoj inter $B_2$-levoj uzas la ŝanĝojn inter iliaj $r$-bildoj. Tuta familio de $B_2$-argumentkoordinatoj de devena konstruilo reakiras la familion ĉe $B_1$. Ĉe ĉiu ĝeneraligita malnova argumento elektu $B_2$-levon, legu ĝian valoron en $E$ kaj ŝanĝu al la petita $B_1$-levo. La leĝoj pri ŝanĝo donas sendependecon de elekto kaj naturecon. Restrikti la rezultan familion al $r$-bildo redonas la originan koordinaton. La rafinita konstruilo estas do la ago de $E$ ĉe la reakiritaj argumentoj kaj la $r$-bildo de la rezultlevo. Tio uzas la originan signaturon ĉe $B$.

*Propozicio.* Rafini la kovron konservas la devenintan algebron per natura strikta izomorfio
$ Q_(v_2)(r^*E) ≅ Q_(v_1)(E). $
La izomorfioj komutas kun kunmeto de rafinadoj, la kartezia komparo supre kaj la sinsekvaj kvocientoj de @hit-iterated-descent.

*Pruvo.* La izomorfio sendas $[b_2,x]$ al $[r(b_2),x]$. Ĝi estas injekcia ĉar ŝanĝo inter du $B_2$-punktoj estas la donita ŝanĝo inter iliaj bildoj. Por surĵeteco, levu la malnovan punkton al $B_2$ kaj uzu la ŝanĝon al la bildo de tiu levo. Kesto en la maldekstra kvociento kalkuleblas laŭ ajna $B_2$-levo de ĝia baza linio. Ĝia $r$-bildo estas levo por la dekstra kvociento, kun la samaj komenco kaj flanko en $E$. Ambaŭ kalkuloj donas la saman klason. La projekciita konstruilformulo donas la saman kongruon, ankaŭ por indeksaj kalkuloj de dependaj specosistemoj. La izomorfio do estas strikta. Ĉeno de rafinadoj aplikas sian kunmeton al la reprezentanta levo. En retroirita kvadrato ambaŭ vojoj konservas la kroman bazan koordinaton. En sinsekvaj kvocientoj ambaŭ vojoj forigas la interajn reprezentantojn. Tiuj formuloj donas la saman valoron ĉe ĉiu reprezentanto en la koncernaj diagramoj. Du kovroj havas komunan rafinadon $B_1 times_B B_2 arrow B$, kies projekcioj estas retiroj de la kovroj kaj kies kunmetaĵo estas denove punkte surĵeta unuforma fibrado. $square$

=== Ordinaraj komparoj en la kvadrato

Supozu ke ĉiu eĝo de la kartezia kvadrato havas kontrolitan ordinaran laŭvortan reindeksadon kaj ke la du vojoj al la angulo donas la saman ordinaran prezenton kaj operaciojn laŭ la retroiraj identigoj. Postulu la aritkoordinatojn de @hit-iterated-descent ĉe la vertikalaj eĝoj. Skribu $alpha_v:H_(B') arrow v^* H_B$ por la strikta komparo de ordinaraj komencaj algebroj kaj analoge $alpha_k,alpha_j,alpha_w$. Tiam kiel striktaj mapoj el $H_(C')$,
$ w^*(alpha_k) alpha_w = j^*(alpha_v) alpha_j, $
kun la kanona retroira izomorfio de la celaj algebroj. Pro la angula kongruo ambaŭ estas striktaj mapoj al la sama algebro, do ili egalas per komenceco.

Se $alpha_v$ estas izomorfio, tiam $alpha_j$ estas izomorfio ĝuste kiam kaj $alpha_k$ kaj $alpha_w$ estas izomorfioj. La devenaj datumoj sur $H_(B')$ el @hit-iterated-descent retiriĝas laŭ $j$. Se $alpha_j$ estas izomorfio ili donas kongruajn datumojn sur $H_(C')$, do $alpha_w$ estas izomorfio laŭ tiu teoremo. La kompara egaleco tiam faras $w^*(alpha_k)$ izomorfio. Punkta surĵeteco de $w$ reflektas izomorfiojn de striktaj algebroj, ĉar oni povas kontroli ĉiun komponantan bijekcion ĉe levo. La inverso de bijekcia strikta mapo konservas la operaciojn aplikante la konservan ekvacion al la inversaj bildoj de la enigoj. Tiel $alpha_k$ estas izomorfio. La inversa implico sekvas el la kompara egaleco.

La devena komparo validas ankaŭ kiam ordinaraj komparoj fiaskas. Por unupunkta signaturo prenu $B$ kun du diskretaj parametroj. La kovro $v$ estas identa ĉe la unua kaj estas la projekcio $A arrow 1$ de la kuntirebla etikeda antaŭfasko de @hit-iterated-descent ĉe la dua. Ĝi estas punkte surĵeta unuforma fibrado. Finaj levoj ĉe la dua parametro ne estas unikaj, do $alpha_v$ ne estas strikta izomorfio laŭ @hit-unique-parameter-lifts. Retiro laŭ la inkludo de la unua parametro donas la identan kovron, kie $alpha_w$ estas izomorfio. Ordinara strikta komenceco povas do dependi de la kontrolata parto de la kovro eĉ por konstruiloj kun senkomponaj randoj.
