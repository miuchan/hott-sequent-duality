== Kontroli komponadon kun ĝia formita tipo <cubical-checked-kan-judgements>

Finia kodlingvo donas bazlinion, kapon kaj tutajn flankliniojn de heterogena malferma skatolo. Naturaj mapoj interpretas valorojn en la efektiva formita fibra familio kaj komutas kun la projekcioj. `CubicalCheckedKanJudgement` akceptas ĝuste la skribitajn limkondiĉojn. Se ambaŭ interpretoj reflektas egalecon, tiu kontrolo samvaloras la efektivajn tipajn ekvaciojn ĉe kapo kaj flankoj, iliajn subajn ekvaciojn kaj la tutliniajn interkovrojn.

*Teoremo.* Du akceptitaj prezentoj donas la saman malferman skatolon ĝuste kiam la parametroj kaj kapoj egalas, la unuiĝoj de facoj egalas, kaj la tutaj flanklinioj egalas sur ĉiu kruca interkovro. La finiaj kodoj decidas tiujn kondiĉojn. Kun egalec-reflektanta interpreto la komparo karakterizas ankaŭ egalecon de la interpretitaj skatoloj. Ĉiu elektita komponado en tiu familio donas egalajn rezultojn por egalaj prezentoj.

*Pruvo.* `CubicalCheckedBoxComparison` komparas la unuiĝojn de facoj per du inkluzivoj de generitaj gardoj. Por ĉiu paro de vicoj el la du flankoj ĝi komparas la tutan linion ĉe ilia interkovra faco. Ĉiu aktiva kubo ricevas skribitan vicon de ambaŭ prezentoj, do la kruca testo identigas la tutajn murvalorojn. Ekstensieco pri parametro, kapo, faco kaj muro donas egalecon de la skatoloj. Inverse, egala skatolo identigas la valorojn de ĉiuj vicoj, kiuj liveras ĝin ĉe la sama kubo. Natureco de la interpreto transportas la kondiĉojn, kaj reflektado de ambaŭ mapoj donas la inverson. La finia ekzemplo komparas du apartajn facojn al unu kunigita vico kaj malakceptas vicon sur nur unu faco. $square$

La kompililo legas la interpretitajn kapon kaj tutan muron aparte, plenumas la elektitan komponadon kaj kombinas ĝin kun la forma grafeo de la efektiva tipo. Ĉiu fina plenumo redonas la saman tipon, membron kaj supran fibran ekvacion. Posta tranĉo ricevas tiun indeksitan juĝon. Signita rekontrolo konservas la interpretitan skatolon, la membron kaj la skribitajn suprajn flankojn. Se la parametra mapo faktoriĝas tra ekstera mapo, levu la interpreton tra la kartezia komparo de la montrata tiro. Projekcio de la levita interpreto redonas ĉiun originan valoron. La elektita komponado en la tirita familio estas la levita Kan-operacio, do la projekcio de la kompilita membro estas la origina kompilita membro.

=== Rekursia kontrolo kaj dependa uzo

`CubicalRecursiveKanJudgements` fermas finian termlingvon sub nestita heterogena komponado en donita efektivigebla familio. Lokkerna regulo donas kodon por unu elektita komponado en akceptita finia skatolo kaj atestas ĝian signifon. La rekursia kontrolilo unue traktas la kapon kaj ĉiun kompletan flanktermon, kontrolas la rezultajn limojn kaj uzas la lokan operacion. Kapo kaj flankoj retenas siajn efektivajn derivaĵojn. Iliaj grafeoj eniras la kontrolon ĉe la skribitaj vicindicoj, tiel ke la ekstera grafeo dependas de la efektive kalkulitaj argumentoj.

La plenumebla rezulto samvaloras induktan sintezan juĝon, kun la efektivaj malsupraj, bazaj kaj interkovraj ekvacioj ĉe ĉiu nodo. Signita tiro de akceptita esprimo restas akceptita. La indukto garantias, ke kodoj por la argumentoj prezentas la tiritajn membrojn. Egaleco de la bazlinio, kapo kaj ordigitaj flankaj legoj transportas la liman validecon kaj identigas la interpretitajn skatolojn. Natureco de elektita komponado identigas la rezultajn membrojn eĉ kiam la kerno elektas alian kodon. Ĉiu fina plenumo liveras la indeksitan membron. La Nat-ekzemplo nestas skatolon en kapo kaj alian en flanko, konservas ambaŭ grafeojn kaj malakceptas konfliktan malsupran ekvacion en la interna flanko.

`CubicalCheckedRussellSynthesis` kompilas alian specon de dependeco. La efektiva malkodita rezulto de finia Russell-skatolo iĝas la domajno de dependa sumo, kaj dua skatolo estas kontrolata en la formita sumo. La grafeo planas la duan projekcion en la fibro difinita per ĝia unua valoro. La fina rezulto ekzakte egalas al la elektita komponado kaj uzas la elektitan Russell-kodon. Tio respektas signitan rekontrolon kaj tiron, kiu transportas ambaŭ sumkampojn kaj la interpreton. La plenumebla ekzemplo elektas naturajn nombrojn per la unua skatolo, uzas duan familion kun $n+1$ membroj ĉe $n$, kaj ricevas etikedon tri en la kvarelementa fibro.

=== Rekursia kerno sur kalkulita universa ĉarto <cubical-russell-chart-kernel>

Estu prezentita ŝablonfamilio kun preciza kerno. Interpretu finian universan skatolon klasifikante la ŝablonon ĉe la skribitaj parametrokodoj. Elektu skribitan vicon kaj signitan ĉarton, kiu devigas ĝian gardon.

*Teoremo.* Post stokado de la efektiva Russell-komponado, ĝia restrikto al tiu ĉarto havas precizan rekursian kernon. Daŭrigo en tiu familio kalkulas en la laŭlitera restriktita dekodita tipo kun ĝia elektita Kan-operacio.

*Pruvo.* La atesto de la stokita kodo identigas la eligon kun la elektita universa kunmetaĵo. La plenflanka leĝo identigas ĝian restrikton kun la efektiva supra kodo de la elektita vico. Natureco de klasifiko identigas tiun kodon kun la ŝablono nomita per la supra fino de la restriktita skribita linio. La retirita kerno de @cubical-named-kernel-pullback prezentas tiun tipon. Transportu ĝin laŭ la egaleco de la tutaj Russell-kodoj. La unua grafeo plenumiĝas antaŭ la atribuo de la daŭrigo, kiu do estas tipita ĉe la efektive stokita kodo. La projekcio de ĝia fina rezulto kongruas kun infero en la nomita ŝablono. $square$

En `CubicalRussellChartKernel` la komponakso estas $i$ kaj la du eksteraj aksoj estas $j$ kaj $k$. La vico ĉe $j=1$ nomas la moviĝantan Glue-ŝablonon ĉe $i and k$. La elektita ĉarto fiksas $j=1$ kaj lasas $k$ libera. La dekodita familio konservas la moviĝantan internan facon, kun bulea bazo kaj partaj etikedoj en $"Fin"(2)$. La daŭrigo transiras tiun linion per kontrolita komponado kaj malgluas la rezulton. La efektivigebla kodo kaj la planita grafeo donas la supran parametron unu kaj la etikedojn malvero kaj vero.

=== Kongruaj kernoj ĉe interkovraj universaj ĉartoj <cubical-russell-chart-overlap>

Konsideru du aktivajn vicĉartojn de la sama stokita universa kunmetaĵo. Pluaj signitaj restriktoj povas doni ekvivalentajn kunmetitajn kubajn mapojn en la originalan eksteran kubon.

*Teoremo.* Sur tia interkovro, la du elektitaj Russell-tipoj egalas, inkluzive de siaj restriktoj kaj elektitaj Kan-operacioj. Tiu egaleco donas relativan izomorfion konservantan komponadon en ambaŭ direktoj. Kodparo de unu vico povas esti rekontrolata en la alia kun la samaj parametro- kaj membrokodoj, kaj ĝi projekciiĝas al la sama efektiva ŝablonmembro.

*Pruvo.* Sinsekva restrikto de ĉiu elektita tipo egalas restrikton de la stokita kodo laŭ la kunmetita mapo. Ekvivalentaj mapoj agas same sur la efektiva universo. La kontrolita interkovro komparas la tutajn flankliniojn antaŭ preni iliajn suprajn finojn, do la supraj nomoj signas la saman ŝablonparametron. La kongrueca testo de la samaj parametro- kaj membrokodoj do sukcesas en ambaŭ prezentoj. La projekciita signifo estas la sama origina membro. $square$

En `CubicalRussellChartOverlap`, la eksteraj gardoj estas $j=1$ kaj $k=1$, kun respektivaj linioj $i and t$ kaj $i and (t or not j)$. Ili kongruas sur la interkovro, kie $t$ restas libera. Ĉiu vico povas liveri la kontrolitan daŭrigon tie, kun valoroj du kaj unu en la sama trielementa supra fibro. Ĉe du fermitaj ĉartoj ekster la interkovro, la efektive dekoditaj fibroj estas etikedtabeloj en $"Fin"(1)$ kaj $"Fin"(3)$. Ĉiuj membroj de la unua egalas, kaj la dua havas distingajn membrojn, do la fibroj malsamas.

=== Kunmeti kalkulitajn membrojn sur la deklarita faco <cubical-russell-member-patching>

Al ĉiu universa vico aldonu kontrolitan membrokodon. Sur la gardo de la vico komparu ĝian parametrokodon kun la supra tipparametro. Sur ĉiu interkovro komparu la du membrokodojn. Ambaŭ testoj uzas finian komparon sur signitaj ĉartoj.

*Teoremo.* Akceptitaj vicdatumoj donas unikan naturan partan sekcion de la dekodita membrofamilio sur la unio de la universaj vicoj. Ĉe ĉiu signita kubo en tiu unio, la membro estas indeksita per la restrikto de la efektive stokita Russell-kunmetaĵo. Restrikto al ajna aktiva vico retrovas la membron de tiu vico.

*Pruvo.* Elektu vicon kun valida gardo kaj restriktu ĝian membrokodon. La finia gardotesto trovas vicon ĝuste en la deklarita unio. Se plua substituo ŝanĝas la elektitan vicon, la malnova restas aktiva kaj la interkovra egaleco identigas ambaŭ restriktitajn membrojn. Tio pruvas naturecon kaj sendependecon de la elekto. La plenflanka leĝo de la universo identigas la supran kodon de la vico kun la stokita kodo ĉe la demandata kubo. La kongrueca testo metas la membron en tiun efektivan fibron. Ĉiu kubo en la subteno havas aktivan vicon, do sekcio kun la samaj lokaj valoroj estas unika. Dum planita demando oni unue plenumas la universan grafeon kaj poste legas la elektitan membron el la kompilita daŭrigo. Ĝia atesto identigas la rezulton kun la valoro de la kunmetita sekcio. $square$

En `CubicalRussellMemberPatching`, du daŭrigoj en la moviĝanta Glue-ŝablono donas malsamajn rezultojn sur siaj ekskluzivaj ĉartoj. La plenumebla serĉo donas malveron sur unu, veron sur la alia kaj nenian rezulton ekster la unio. La efektivaj planitaj komponadoj liveras la samajn elektitajn membrojn. Ŝanĝo de etikedo sur la interkovro estas malakceptata eĉ kiam la universaj tiplinioj ankoraŭ kongruas.

=== Kunmeti daŭrigojn el malsamaj prezentoj <cubical-mixed-template-patching>

La tiplinioj de unu universa paketo uzas komunan prezenton. La valoro de vico povas esti kalkulata en alia registrita familio, se natura mapo al la komuna familio havas kongruan kodtradukon. Strikta relativa izomorfio donas tian transiron kiam ĝia ago sur kodoj estas donita.

*Teoremo.* Kontrolu ĉiun daŭrigon en ĝia origina familio kaj traduku la rezulton antaŭ la kontrolo de la paketo. La akceptita paketo kunmetas la efektivajn tradukitajn membrojn sur la deklarita faco. Nurkoda preparo kongruas kun la paketo el la planitaj kampoj. Signita rekontrolo de vico transportas ĝian tradukitan semantikan membron per restrikto.

*Pruvo.* La rekursia kontrolilo konservas la kalkulgrafon de la origina familio. La traduko legas la efektivan eligon, kaj ĝia ĝusteco identigas la legon kun la signifo de la tradukita kodo. La paketo kontrolas supran kongruon kaj interkovran egalecon en la komuna prezento. La finia serĉo elektas la tradukitan kampon kaj legas la originan grafon post stokado de la universa radiko. La subteno kaj legado sekvas el @cubical-russell-member-patching. Rekontroli la originan termon donas la restriktitan membron, kaj la natureco de la traduko identigas ĝian bildon kun restrikto de la antaŭa rezulto. $square$

En `CubicalMixedTemplatePatching`, unu vico kalkulas en la moviĝanta konservita Glue-familio kaj la alia en ĝia bulea bazo super la intervalo. Pakado kaj malgluado donas striktan relativan izomorfion, kiu konservas ambaŭ elektitajn Kan-operaciojn. La dua vico pakas la efektive kalkulitan bulean membron. La komuna kontrolita paketo liveras malveron kaj veron ĉe la du ekskluzivaj ĉartoj, kaj la interkovro kontroliĝas post la ŝanĝo de prezento.

=== Komponado en konservita Glue

`CubicalCheckedGlueComposition` sendas la finie kontrolitajn kapon kaj tutajn flankliniojn en la efektivan konservitan Glue-familion kaj plenumas la elektitan relativan fibretendon kaj korekton. Ĉiu fina plenumo liveras la indeksitan Glue-membron kaj ĝian malkoditan interpreton. Signita rekontrolo konservas la rezultojn, ĉiun supran flankon kaj la partan komponadon sur la tutlinia faco. Ĉe nove elmontrita supra punkto, malfermi la rezulton legas valoron de la elektita relativa etendo. En la ekzemplo la interna faco estas propra laŭ la linio kaj plena ĉe la supra fino. La bulea inversionkvivalento donas veran korektitan bazetikedon kaj malveran malfermitan partan etikedon.
