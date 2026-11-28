#import "../../math/notation.typ": Idmap, Map

#let Alg = math.op("Alg")
#let Hit = math.op("HIT")
#let Lex = math.op("Lex")

== Semantika indukto por ĉelaj monadoj <hit-cell-monads>

Prenu bonegan modelkategorion $cal(M)$ laŭ Lumsdaine kaj Shulman. Ĝi estas simpleca, kombinatorika, dekstre propra kaj simplece loke kartezia fermita. Ĉiuj monomorfioj estas kofibrigoj, kaj kofibrigoj estas stabilaj sub limoj. Uzu la komprenkategorion de fibraj objektoj kaj fibrigoj kun ĝia disigo per lokaj universoj. Fiksu parametrizitan ĉelan monadon $T$, kies parametroj kaj monadoj en la tranĉaĵoj estas karteziaj sub bazŝanĝo. Ĉiu instanco de $T$ komenciĝas ĉe la identa monado kaj aldonas monadĉelojn per puŝeltiroj. Ĉiu ĉelo havas polinoman funktoron $P$, simplecan kofibrigon $K arrow L$ kaj algluan mapon de la libera monado sur $P(-) ⊗ K$ al la antaŭa monado. Ĉi tie $⊗$ estas simpleca kopotenco en la tranĉaĵo. @lumsdaine-shulman-cell-monads

*Teoremo (ĉel-post-ĉela semantika indukto).* Por ĉiu parametro, la elektita portanto $H$ havas semantikan kapregulon strikte stabilan sub reindeksado. Por la montra mapo $p:E arrow H$ de la motivo, la antaŭaj ĉeloj jam faras el $p$ algebran morfion. Skribu $a_E:P(E) ⊗ K arrow E$ por la randa ago, $c_H:P(H) ⊗ L arrow H$ por la konstruila ago, kaj $i_E$ por la randa inkludo. Montra metodo ĉe tiu ĉelo estas mapo $m:P(E) ⊗ L arrow E$ kun
$ m i_E = a_E, quad p m = c_H (P(p) ⊗ Idmap_L). $
Por la elektita sekcio $e:H arrow E$, la komputo estas $e c_H = m (P(e) ⊗ Idmap_L)$. La elimino ĉe konkreta $u:H$ riceviĝas per anstataŭigo laŭ ĝia sekcio.

*Pruvo.* La universala eco de la monada puŝeltiro esprimas algebron kiel la antaŭan algebron kaj agon de la nova libera generilo. La unua ekvacio certigas interkonsenton sur la alglua rando. La dua certigas konservon de la nova ago per $p$. Ĉe lima etapo la kongruaj antaŭaj agoj donas agon de la kolima monado. Tiel la ĉelaj metodoj estas precize la montraj $T$-algebroj super $H$. Teoremo 13.1 de Lumsdaine kaj Shulman donas strikte stabilajn tipale komencajn algebrojn kun elektitaj sekcioj post disigo per lokaj universoj. La sekcio estas algebra mapo, do ĝi plenumas la komputekvacion ĉe ĉiu ĉelo. En la disigita komprenkategorio ĝi estas dependa termo super $Gamma . H$, nome la kapo ĉe la ĝenerala enigo. Anstataŭigo laŭ la sekcio de aparta $u$ donas la koncernan eliminon. Strikta stabileco kaj la komponantaj ekvacioj por levoj kaj sekcioj donas la interŝanĝon de la kapo. $square$ @lumsdaine-shulman-cell-monads

Ekzemple, la dua ĉelo de la propozicia trunkigo havas $P(X)=X times X$ kaj la du projekciojn kiel finpunktojn. La montra metodo estas linio super la koncerna linio en $H$, kaj la komputekvacio uzas la du induktajn rezultojn per $P(e)=e times e$. Ĉi tiuj estas mapaj egalecoj en modelo kun simplecaj ĉeloj. Realigo de juĝa komputregulo por specifa identectipo bezonas komparon de ĝiaj dependaj randoj kun tiuj linioj. @lumsdaine-shulman-cell-monads

== Liberaj finiaj kompletigoj per pli altaj induktaj tipoj <hit-finitary-completion>

Skribu $cal(Q)_s$ kaj $cal(Q)_t$ por la $(infinity,1)$-lokalizoj de la sekventa kaj terma kuntekstokategorioj. La fibrigaj strukturoj establitaj en @homotopy-localization kaj Propozicio 7.5.6 de Cisinski donas finiajn limojn en ambaŭ. Do la ekvivalento $F:cal(Q)_s ≃ cal(Q)_t$ de @homotopy-localization estas en $Lex$, la kategorio de malgrandaj finie kompletaj $(infinity,1)$-kategorioj kaj finilimo-konservaj funktoroj. Uzu komunan universon por grandeco. @cisinski

Uzu la finian limmetateorion de Uemura. Super $C$ en $Lex$, la libera limmetateorio donas algebran fibron $Alg_C(t)$ por ĉiu limteorio $t$. Objekto de $Hit$ havas komencajn algebrojn en tiuj fibroj en la senco de $(infinity,1)$-kategorioj, kun kartezia elekto laŭ Difino 4.7. La forgesema funktoro $U:Hit arrow Lex$ estas atingebla dekstra adjunkto laŭ Teoremo 4.16 de Uemura. Ĝia maldekstra adjunkto $L$ libere aldonas la finiajn pli altajn induktajn tipojn de tiu formalismo. @uemura-hits

*Teoremo.* La lokaliza komparo induktas ekvivalenton $L cal(Q)_s ≃ L cal(Q)_t$ en $Hit$, kongruan kun la adjunkta unuo. Ĝi identigas la algebrajn fibrojn de respondaj limteorioj kaj la sekciajn spacojn de respondaj algebraj mapoj en komencajn algebrojn.

*Pruvo.* Apliku $L$ al $F$ kaj ĝia inverso. La natureco de la unuo donas la kongruecon. La funktora algebra semantiko de Lemo 4.11 kaj Notacio 4.12 de Uemura sendas la ekvivalenton al ekvivalentoj de la totalaj kategorioj de limteorioj kaj iliaj algebroj. Prenante fibrojn oni ricevas la komparon, ankaŭ por respondaj fibroj jam difinitaj en la originaj lokalizoj. Se $H$ estas komenca en algebra fibro $cal(A)$, la spaco de algebraj sekcioj de $p:E arrow H$ estas la homotopia fibro de $Map_(cal(A))(H,E) arrow^(p compose -) Map_(cal(A))(H,H)$ ĉe $Idmap_H$. Ambaŭ bildigaj spacoj estas kuntireblaj pro komenceco, do ankaŭ la fibro estas kuntirebla. Ekvivalento de fibroj identigas tiujn spacojn, la komponmapon kaj la identan punkton. $square$ @uemura-hits

La libera kompletigo donas finian semantikan strukturon post lokalizado. Strikta regulo en la origina sintakso ankoraŭ bezonas interpreton de siaj elektitaj juĝaj ekvacioj. La formalismo de Uemura ne inkluzivas senfiniajn parametrojn kaj lasas malferma la plenan interpreton de pli altaj induktaj-induktaj signaturoj en la limmetateorio. @uemura-hits
