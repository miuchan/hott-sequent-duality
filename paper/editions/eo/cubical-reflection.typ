#import "../../math/notation.typ": fst, snd

== Reflekto ĉe dependaj tipoj <cubical-dependent-reflection>

Kondiĉa neŭtralo konsistas el blokita tipita spino, kribrilo de limigoj kie ĝi komputiĝas, kaj natura parta atesto tie. Reflekto devas reakiri la donitan ateston sur ĝia subteno. Dormanta kadro konservas finitajn tipitajn argumentojn kaj uzas iliajn limigajn operaciojn. La kadro bezonas tipitan relegon kaj devas resti blokita ekster la deklarita gardo sub ĉiu permesita limigo. Supozu tian reflekton kaj sonan normalan relegon ĉe la donitaj domajnaj, celaj kaj finpunktaj strukturoj. @sterling-angiuli

- Por dependa produto, prenu ĉiun permesitan limigon kaj atestitan argumenton. Aldonu aplikan kadron. Sur la origina kondiĉo apliku la donitan funkcian ateston al la argumento kaj reflektu en la cela strukturo. La limo estas do ĝusta ĉe ĉiu argumento.
- Por dependa sumo reflektu la unuan projekcion uzante $fst(w)$ sur la kondiĉo. Uzu la rezulton por reindeksi la duan familion kaj reflektu la duan projekcion kun $snd(w)$. Tiu datumaro havas la ĝustan tipon ĉar la unua reflekto reakiras la donitan unuan projekcion sur la kondiĉo.
- Por dependa vojo kaj dimensia esprimo $r$, reflektu la aplikon kun datumoj sur $chi or (r=0) or (r=1)$. Sur $chi$ uzu la donitan vojan ateston ĉe $r$, kaj sur ĉiu finpunkta faco uzu la deklaritan ateston. La finpunktaj leĝoj donas kongruon sur interkovroj. La regulo pri anstataŭigo de facaj atomoj konservas la aktivigan kondiĉon. @cchm

Tipa relego uzas la normalan domajnon kaj la familion ĉe freŝa reflektita variablo, aŭ la tiplinion kaj ĝiajn finpunktojn. Terma relego uzas abstraktadon, parigon aŭ dimensian abstraktadon kun la koncernaj $eta$-leĝoj. Sona relego ĉe freŝa variablo ne jam donas reludadon ĉe ĉiu dependa argumento. La plia kondiĉo estas precizigita en @cubical-ready-cuts.

== Elimino de atestitaj naturaj nombroj <cubical-natural-elimination>

Uzu bonfonditan prezenton de naturaj datumoj per nulo, posteulo kun sia antaŭulo, kongrua kovra familio, aŭ neŭtralo kun konataj valoroj sur sia kondiĉo. Tial aktiva valoro povas veni de totala recepto, sed ĝi estas ĉiam strikta subarbo. Limigo limigas kampon aŭ elektas ekzistantan valoron. La aktiviga recepto de @cubical-natural-handler resendas flankon, nulon aŭ posteulon de kompono je pli malgranda limo. Ĝi do povas konservi bonfonditecon de la eniraj datumoj. La bonfondita rango por elimino diferencas de la nombra posteullimo por kompono.

Supozu strukturon por la motivo ĉe ĉiu atestita natura valoro, totalajn naturajn metodojn por nulo kaj posteulo, kaj reflekton ĉe la rezulto kiu ĝuste reakiras partajn datumojn. Nulo redonas la metodon. Ĉe posteulo unue eliminu la antaŭulon. Ĉe kovro kungluu la eliminitojn. Ĉe neŭtralo aldonu eliminan kadron kaj, sur la aktiviga kondiĉo, eliminu la respondajn striktajn subarbojn por provizi ĝiajn datumojn al reflekto. Ĉiu fakta voko traktas jam konservitan kampon sen listigi ĉiujn geometriajn okazojn. La reflekta rando, unikeco de kungluado kaj la CCHM-komputoj por nulo kaj posteulo pruvas naturecon kaj sonan relegon. Komparo kaj reludado por la tuta signaturo ankoraŭ bezonas pruvon. @cchm
