#set document(title: [Odwrotne próbkowanie z odrzuceniem], author: "Lech Mazur")
#set page(paper: "a4", numbering: "1")
#set text(lang: "pl")
#set heading(numbering: "1.")
#set par(justify: true)

#let CtLt = math.op("CtLt")
#let CtEq = math.op("CtEq")
#let CtSelect = math.op("CtSelect")
#let CtSwap = math.op("CtSwap")
#let NonRej = math.op("NonRej")
#let TV = math.op("TV")
#let Bin = math.op("Bin")
#let Zeros = math.op("Zeros")
#let EncodePcSec = math.op("EncodePcSec")
#let DecodePcSec = math.op("DecodePcSec")
#let EncodeMemSec = math.op("EncodeMemSec")
#let DecodeMemSec = math.op("DecodeMemSec")
#let Sort = math.op("Sort")
#let Unsort = math.op("Unsort")
#let Cmp = math.op("Cmp")
#let Cnt = math.op("Cnt")
#let ok = $"ok"$
#let wt = math.op("wt")
#let band = math.class("binary", "&")
#let Emb = math.op("Emb")
#let Rd = math.op("Rd")
#let lean(name) = text(size: 0.85em, fill: luma(100), par(justify: false)[(Lean: #raw(name))])

#let env(name, body, title: none) = block(width: 100%)[*#name#if title != none [ (#title)].* #body]
#let theorem(n, body, title: none) = env("Twierdzenie " + str(n), body, title: title)
#let lemma(n, body, title: none) = env("Lemat " + str(n), body, title: title)
#let proof(body) = block(width: 100%)[_Dowód._ #body #h(1fr) $qed$]

#let pseudo-line = counter("pseudo-line")

#let L(indent, body) = {
  pseudo-line.step()
  grid(
    columns: (1.8em, 1fr),
    column-gutter: 0.6em,
    align: (right, left),
    text(size: 0.85em, fill: luma(100), context pseudo-line.display()), pad(left: indent * 1.5em, body),
  )
}

#let H(body) = pad(left: 2.4em, body)

#let alg(body) = {
  pseudo-line.update(0)
  block(
    width: 100%,
    breakable: false,
    stroke: (top: 0.8pt, bottom: 0.8pt),
    inset: (y: 0.6em),
    align(left, body),
  )
}

#let cm(body) = h(1fr) + text(fill: luma(100), size: 0.9em)[$triangle.stroked.r$ #body]

#show figure.where(kind: "algorithm"): set figure.caption(position: top)
#show figure.where(kind: "algorithm"): set block(breakable: false)

#align(center)[
  #title()
  #text(size: 1.2em, context (document.author.join(", ")))
]

#v(1.5em)

= Wstęp

== Problem

ML-KEM to standaryzowany przez NIST algorytm uzgadniania klucza (KEM), odporny na ataki komputerów kwantowych. Strona A publikuje klucz publiczny, strona B używa go do zaszyfrowania wspólnego sekretu, a~A odzyskuje sekret za pomocą klucza prywatnego. Większość klucza publicznego to ciąg liczb całkowitych z~$ZZ_q = {0, 1, dots, q - 1}$ dla $q = 3329$. W~wariancie ML-KEM-768 jest ich 768. Przyjmujemy, że są one jednostajnie losowe (w~ML-KEM wynika to z~założenia o~trudności problemu LWE, ang. _learning with errors_), ale ich zapis łatwo rozpoznać. W~niektórych zastosowaniach, na przykład przy ukrywaniu protokołu przed obserwatorem sieci albo w~uwierzytelnianiu hasłem, klucz powinien być nieodróżnialny od ciągu losowych bitów.

Zapis każdej z~tych liczb na 12 bitach tego nie zapewnia. Na 12 bitach mieści się zbiór $W = {0, 1, dots, 4095}$, a~wartości z~przedziału $[q, 4095]$ stanowią 18,7% jego elementów, więc w~jednostajnym ciągu liczb z~$W$ występują często. W~zapisie tych liczb nie pojawią się nigdy. Dla 768 liczb prawdopodobieństwo, że jednostajny ciąg z~$W$ ich nie zawiera, wynosi około $7 dot 10^(-70)$, więc obserwator rozpozna taki zapis praktycznie bezbłędnie.

== Próbkowanie z odrzuceniem

Odwrotne zadanie ma znane rozwiązanie. Z~jednostajnego ciągu liczb z~$W$ otrzymujemy jednostajny ciąg elementów $ZZ_q$, przeglądając go po kolei: liczbę mniejszą od $q$ _akceptujemy_, a~pozostałe _odrzucamy_. Metoda ta nazywa się próbkowaniem z~odrzuceniem (ang. _rejection sampling_).

== Idea metody

Metoda z~tego dokumentu odwraca ten proces. Losujemy _maskę_, czyli ciąg $n$ liczb z~$W$. Kolejne liczby maski, które zostałyby zaakceptowane, zastępujemy elementami danych, aż umieścimy wszystkie $k$. Pozostałe liczby przepisujemy bez zmian.

Przykład dla liczb 3-bitowych ($b = 3$), $q = 5$, $n = 6$ i~danych $(3, 0, 4)$, czyli $k = 3$:

#align(center, table(
  columns: 7,
  align: center,
  stroke: 0.5pt,
  inset: 5pt,
  [maska], [6], [*2*], [7], [*4*], [*1*], [5],
  [wynik], [6], [*3*], [7], [*0*], [*4*], [5],
))

Dane i~zastępowane liczby są mniejsze od $q$, więc wynik ma te same pozycje akceptowane co maska. Odbiorca odczytuje dane bez znajomości maski: bierze z~wyniku pierwsze $k$ liczb mniejszych od $q$.

Osadzenie nie udaje się, gdy maska ma mniej niż $k$ liczb mniejszych od $q$. Tak jest na przykład dla maski $(6, 2, 7, 4, 5, 7)$, w~której mniejsze od $q$ są tylko dwie liczby. Wtedy trzeba wylosować nową maskę. Prawdopodobieństwo takiego niepowodzenia maleje wraz z~$n$ i~jest zarazem odległością rozkładu wyniku od jednostajnego (twierdzenie~1 i~wniosek~1). Metoda jest alternatywą dla algorytmu Kemeleon @irtf-cfrg-kemeleon-02, rozwijanego w~grupie CFRG, który rozwiązuje to samo zadanie całkowicie inaczej, ponieważ używa arytmetyki wielkich liczb.

#pagebreak()
== Model bezpieczeństwa

Dane, maska i~wynik są tajne, a~publiczne są długości $n$, $k$ i~parametry wariantu. Algorytm nie może zdradzać tajnych wartości przez swoje działanie. Rozważamy dwa poziomy odporności:

- *Model PC* (ang. _program counter_) @pc-sec: ciąg wykonywanych instrukcji, w~tym rozgałęzienia i~liczba iteracji pętli, nie zależy od tajnych wartości.
- *Model MEM*: spełniony jest model PC, a~dodatkowo adresy wszystkich dostępów do pamięci nie zależą od tajnych wartości. Chroni to przed atakami przez pamięć podręczną.

Sekcja~#ref(<sec:algorytmy>, supplement: none) podaje dwa warianty algorytmu: przebiegowy, odporny w~modelu PC, i~z~sortowaniem, odporny w~modelu MEM (sekcja~#ref(<sec:bezpieczenstwo>, supplement: none)).

= Koncepcja <sec:koncepcja>

Rozkład wyniku zależy tylko od kilku cech wyboru pozycji na dane, więc to one stanowią istotę metody. Algorytmy z~sekcji~#ref(<sec:algorytmy>, supplement: none) są sposobami jej realizacji.

== Oznaczenia pojęciowe

Niech $W = {0, 1, dots, 2^b - 1}$ i~$0 < q lt.eq 2^b$. W~ML-KEM jest $b = 12$ i~$q = 3329$, a~w~przykładzie ze~wstępu $b = 3$ i~$q = 5$. Dowody nie korzystają z~konkretnych wartości $b$ i~$q$.

Pozycję $i$ ciągu $x in W^n$ nazwiemy _akceptowaną_, gdy $x_i < q$, a~w~przeciwnym razie _odrzucaną_. _Wzorcem akceptacji_ ciągu $x$ jest wektor $alpha(x) in {0, 1}^n$, w~którym $alpha_i (x) = 1$ wtedy i~tylko wtedy, gdy $x_i < q$. Liczbę jedynek w~$alpha$ oznaczymy $wt(alpha)$, a~przez $NonRej(x)$ podciąg elementów akceptowanych, w~kolejności występowania (wyjście próbkowania z~odrzuceniem). Dla ustalonego $k$ niech
$ M_k = {x in W^n : wt(alpha(x)) gt.eq k}. $

Dla rozkładów $P$ i~$Q$ na zbiorze skończonym $X$ odległością wariacyjną (TV, ang. _total variation_) jest
$ TV(P, Q) = max_(A subset.eq X) abs(P(A) - Q(A)). $
Znana jest też równoważna postać $TV(P, Q) = 1 / 2 sum_(x in X) abs(P(x) - Q(x))$, której używa formalizacja w~Lean.

== Selekcja i schemat osadzania

#env("Definicja 1", title: [selekcja])[
  _Selekcją_ nazwiemy funkcję $sigma$, która wzorcowi $alpha in {0, 1}^n$ przypisuje albo symbol $bot$, albo ciąg $p = (p_0, dots, p_(k-1))$ pozycji ze~zbioru ${0, dots, n - 1}$. Selekcja spełnia trzy warunki:

  - (S1) pozycje $p_0, dots, p_(k-1)$ są parami różne,
  - (S2) $alpha_(p_j) = 1$ dla każdego $j$,
  - (S3) $sigma(alpha) = bot$ wtedy i~tylko wtedy, gdy $wt(alpha) < k$.

  Argumentem $sigma$ jest wyłącznie wzorzec $alpha$, więc wybór pozycji nie zależy od wartości elementów maski.
]

#env("Definicja 2", title: [osadzenie i odczyt])[
  Niech $p = (p_0, dots, p_(k-1))$ będzie ciągiem pozycji. Dla $d in ZZ_q^k$ i~$m in W^n$ _osadzenie_ $Emb_p (d, m) in W^n$ powstaje z~$m$ przez kolejne zapisanie $d_0$ na pozycji $p_0$, $d_1$ na pozycji $p_1$ itd. Elementy $ZZ_q$ utożsamiamy przy tym z~liczbami $0, dots, q - 1$ ze~zbioru $W$. _Odczyt_ $Rd_p (y) in ZZ_q^k$ z~ciągu $y in W^n$ ma współrzędne $(Rd_p (y))_j = y_(p_j) mod q$.
]

Dla selekcji $sigma$ określimy schemat $"Enc"_sigma (d, m)$ i~dekoder $"Dec"_sigma (y)$.

- $"Enc"_sigma (d, m)$: niech $p = sigma(alpha(m))$. Jeśli $p = bot$, schemat zwraca $bot$. W~przeciwnym razie zwraca $Emb_p (d, m)$.
- $"Dec"_sigma (y)$: niech $p = sigma(alpha(y))$. Jeśli $p = bot$, dekoder zwraca $bot$. W~przeciwnym razie zwraca $Rd_p (y)$.

Wynik $bot$ odpowiada bitowi $ok = 0$ z~sekcji~#ref(<sec:algorytmy>, supplement: none). Ciąg zwracany wtedy przez algorytmy (maska lub zera) jest odrzucany i~nie występuje w~analizie. Zdarzenie $ok = 1$ oznacza $"Enc"_sigma (d, m) != bot$. Na pozycjach wybranych przez $sigma(alpha(y))$ jest $y_(p_j) < q$, więc odczyt zwraca po prostu $(y_(p_0), dots, y_(p_(k-1)))$.

Wszystkie poniższe stwierdzenia dotyczą zdarzenia $ok = 1$. Koncepcja opiera się na czterech cechach:

+ pozycje na dane wybierzemy wyłącznie na podstawie wzorca akceptacji maski, \ więc dekoder odtwarza je z~samego $y$ (lemat~4),
+ dane są mniejsze od $q$ i~trafiają na pozycje akceptowane, a~reszta jest kopiowana z~maski, \ więc wzorzec akceptacji wyniku jest taki sam jak maski (lemat~2),
+ wybrane pozycje są parami różne (S1), więc każdy wynik ma jednakową liczbę przeciwobrazów (lemat~5),
+ osadzenie zawodzi dokładnie wtedy, gdy pozycji akceptowanych jest mniej niż $k$ (S3).

Lematy użyte w~tych uzasadnieniach i~dowód twierdzenia~1 podano w~dodatku~#ref(<sec:dowod>, supplement: none).

Sposób wyboru pozycji spośród akceptowanych jest dowolny, byleby spełniał (S1)--(S3). Gdyby $sigma$ zależała od wartości elementów maski, a~nie tylko od wzorca, punkt~(d) lematu~4 przestałby zachodzić.

== Rozkład wyniku

#theorem(1, title: [rozkład wyniku])[
  Niech $d$ i~$m$ będą niezależnymi zmiennymi losowymi o~rozkładzie jednostajnym odpowiednio na $ZZ_q^k$ i~$W^n$, a~$Y = "Enc"_sigma (d, m)$. Dla dowolnej selekcji $sigma$ i
  $ delta = 2^(-b n) sum_(t=0)^(k-1) binom(n, t) q^t (2^b - q)^(n - t), $
  zachodzi:

  1. $Pr[Y = bot] = delta$,
  2. $Pr[Y = y] = 2^(-b n)$ dla każdego $y in M_k$,
  3. $Pr[Y = y] = 0$ dla każdego $y in W^n without M_k$.

]

Dowód twierdzenia~1 podano w~dodatku~#ref(<sec:dowod>, supplement: none). Jest on sformalizowany w~Lean#footnote[Kod źródłowy: #link("https://github.com/Le-Maz/pq-pake"), przestrzeń nazw `InvRejSampling`.], gdzie rozkład wyniku jest rozkładem na $W^n union {bot}$. Poniższy wniosek wyprowadza z~twierdzenia~1 postać z~odległością wariacyjną. Punkt~1, czyli odległość rozkładu $Y$ od rozkładu jednostajnego, jest również sformalizowany w~Lean, a~punkty 2--4, dotyczące rozkładu warunkowego, nie.

#env("Wniosek 1")[
  Niech $P_Y$ będzie rozkładem $Y$ na $W^n union {bot}$, a~$Q$ rozkładem jednostajnym na $W^n$, traktowanym jako rozkład na $W^n union {bot}$ z~$Q(bot) = 0$. Wtedy:

  1. $TV(P_Y, Q) = delta = sum_(t=0)^(k-1) binom(n, t) (q / 2^b)^t (1 - q / 2^b)^(n - t)$.

  Niech dalej $k lt.eq n$, więc $M_k != emptyset$. Niech $B = 1$ oznacza zdarzenie $Y != bot$, a~$P$ rozkład $Y$ przy warunku $B = 1$ (rozkład na $W^n$). Wtedy:

  2. $Pr[B = 1] = abs(M_k) / 2^(b n) = 1 - delta$,
  3. $P$ jest rozkładem jednostajnym na $M_k$,
  4. $TV(P, Q) = delta$.
]

Dowód wniosku jest w~dodatku~#ref(<sec:dowod>, supplement: none). Punkt~1 nie wymaga założenia $k lt.eq n$, a~punkt~4 pokazuje, że warunkowanie na powodzeniu nie zmienia odległości od rozkładu jednostajnego.

*Przykład.* Dla $b = 3$, $q = 5$, $n = 6$ i~$k = 3$ z~wstępu pozycje maski są akceptowane niezależnie z~prawdopodobieństwem $5 / 8$, więc
$ abs(M_3) = sum_(t=3)^6 binom(6, t) 5^t 3^(6-t) = 223750, $
przy $8^6 = 262144$ wszystkich ciągów. Zatem $delta = 1 - 223750 / 262144 approx 0,146$. Dla każdego $y in M_3$ istnieje $5^3 = 125$ par $(d, m)$ dających wynik $y$ (lemat~5): dane są wyznaczone jednoznacznie, a~maska ma dowolną wartość z~$ZZ_5$ na każdej z~trzech pozycji danych.

*Wniosek praktyczny.* Parametr $n$ należy dobrać tak, aby $delta$ było pomijalne.

= Algorytmy realizujące koncept <sec:algorytmy>

== Oznaczenia i specyfikacja

Ciągi są indeksowane od zera, $|x|$ oznacza długość $x$, $epsilon$ ciąg pusty, a~$Zeros(n)$ ciąg $n$ zer. Dla algorytmów $b = 12$.

Założymy, że poniższe prymitywy działają w~stałym czasie, bez rozgałęzień zależnych od argumentów i~z~adresami dostępów niezależnymi od argumentów:

- $CtLt(x, y)$ i~$CtEq(x, y)$ zwracają $1$, gdy odpowiednio $x < y$ i~$x = y$, a~w~przeciwnym razie $0$,
- $CtSelect(c, x, y)$ zwraca $x$, gdy $c = 1$, a~w~przeciwnym razie $y$,
- $CtSwap(c, x, y)$ zamienia $x$ i~$y$, gdy $c = 1$. Obie zmienne są zawsze odczytywane i~zapisywane.

Algorytmy $EncodePcSec$ i~$EncodeMemSec_theta$ przyjmują $d in ZZ_q^k$ i~$m in W^n$ i~zwracają $(y, ok)$, gdzie $y in W^n$, a~$ok in {0, 1}$ jest bitem powodzenia. Algorytmy $DecodePcSec$ i~$DecodeMemSec_theta$ przyjmują $y in W^n$ i~$k$ i~zwracają $(d, ok)$. Gdy $ok = 0$, zwrócony ciąg jest bezużyteczny i~musi zostać odrzucony. Parametr publiczny $theta in {0, 1}$ wybiera wariant sieci sortującej (niestabilny dla $theta = 0$, stabilny dla $theta = 1$). Tylko $theta = 1$ jest zgodny z~wariantem przebiegowym (sekcja~#ref(<sec:sortowanie>, supplement: none)).

Pseudokod obu wariantów podaje dodatek~#ref(<sec:pseudokod>, supplement: none). Poniżej znajduje się słowny opis ich działania.

== Wariant przebiegowy

Wariant przebiegowy realizuje selekcję "pierwsze $k$ pozycji akceptowanych" jednym przejściem po ciągu od początku do końca. Koder zastępuje kolejne pozycje akceptowane kolejnymi elementami danych, dopóki dane się nie skończą, a~wszystkie pozostałe pozycje przepisuje z~maski. Dekoder przechodzi po wyniku w~tej samej kolejności i~zbiera wartości z~pierwszych $k$ pozycji akceptowanych, ignorując resztę. Bit powodzenia jest równy $1$ dokładnie wtedy, gdy w~ciągu znalazło się co najmniej $k$ pozycji akceptowanych.

Pętla zawsze wykonuje $n$ iteracji, a~każda decyzja zależna od danych (czy wartość jest mniejsza od $q$, czy dane się już skończyły, co zapisać) jest podejmowana prymitywami stałoczasowymi, bez rozgałęzień. Po wyczerpaniu danych koder nadal odczytuje jakiś element tablicy danych, ale jego wartość jest ignorowana, dzięki czemu odczyt nie wychodzi poza tablicę i~nie wymaga osobnego przypadku. Dekoder analogicznie przy pozycjach niebiorących udziału w~odczycie zapisuje do bieżącej komórki wartość, którą ona już ma.

== Wariant z sortowaniem <sec:sortowanie>

Wariant z~sortowaniem usuwa zależność adresów pamięci od tajnego wzorca akceptacji (sekcja~#ref(<sec:bezpieczenstwo>, supplement: none)). Idea jest następująca: maskę dopełnia się wartościami odrzucanymi do długości będącej potęgą dwójki, po czym przenosi się elementy akceptowane na początek za pomocą sieci sortującej, której struktura zależy tylko od długości. Klucz elementu mówi, czy został odrzucony, więc po sortowaniu wszystkie elementy akceptowane poprzedzają odrzucane. Koder nadpisuje danymi pierwsze $k$ elementów, a~następnie cofa sortowanie, odtwarzając zapisane w~jego trakcie decyzje o~zamianach w~odwrotnej kolejności. Osadzenie się udaje wtedy i~tylko wtedy, gdy $k$-ty element po sortowaniu jest akceptowany. Dekoder sortuje wynik tak samo i~odczytuje pierwsze $k$ elementów, zerując te odrzucone, aby przy niepowodzeniu zwrócony ciąg nie zawierał wartości spoza $ZZ_q$.

Parametr publiczny $theta$ wybiera, czy sortowanie jest niestabilne, czy stabilne. W~wariancie stabilnym remisy między kluczami rozstrzyga pierwotne położenie elementu, więc wynik sortowania jest jednoznaczny, a~elementy akceptowane zachowują po sortowaniu swoją pierwotną kolejność. Pierwsze $k$ elementów po sortowaniu to wtedy dokładnie pierwsze $k$ pozycji akceptowanych, czyli ta sama selekcja co w~wariancie przebiegowym. Dla $theta = 1$ oba warianty są zatem w~pełni interoperacyjne: dla $ok = 1$ jest $EncodeMemSec_1 (d, m) = EncodePcSec(d, m)$ i~$DecodeMemSec_1 (y, k) = DecodePcSec(y, k)$, więc strony mogą wybrać wariant niezależnie, zależnie od wymaganego modelu odporności. Dla $theta = 0$ selekcja zależy od szczegółów sieci sortującej. Poprawność i~rozkład wyniku są zachowane, bo selekcja spełnia (S1)--(S3), ale zakodowanego ciągu nie da się odczytać wariantem przebiegowym ani wariantem z~innym $theta$. Koder i~dekoder muszą używać tej samej wartości $theta$.

Użyta sieć sortująca to sieć bitoniczna Batchera @batcher-sorting-networks o~$N = 2^L$ wejściach. Liczy ona
$ Cnt(N) = N / 2 dot (L (L + 1)) / 2 $
komparatorów (dla $N = 512$ jest to $11520$, dla $N = 1024$ jest to $28160$), więc wariant wymaga $Theta(N log^2 N)$ operacji wobec $Theta(n)$ w~wariancie przebiegowym. Dokładną konstrukcję sieci podaje dodatek~#ref(<sec:pseudokod>, supplement: none).

= Bezpieczeństwo w modelach PC i MEM <sec:bezpieczenstwo>

*Wariant przebiegowy (model PC).* Liczba iteracji pętli wynosi $n$, a~jedyne rozgałęzienia, czyli obsługa przypadków $k = 0$ i~$n < k$, zależą od długości publicznych. Wszystkie decyzje zależne od danych realizują prymitywy stałoczasowe. Indeks, pod którym odczytywana (przy kodowaniu) lub zapisywana (przy dekodowaniu) jest tablica danych, zależy jednak od liczby dotąd napotkanych pozycji akceptowanych, czyli od tajnego wzorca akceptacji, więc wzorzec dostępów do tej tablicy ujawnia informację. Wariant jest odporny w~modelu PC, ale nie na ataki przez pamięć podręczną.

*Wariant z sortowaniem (model MEM).* Rozgałęzienia zależą tylko od $k$, $n$ (a~więc $N$) i~$theta$, a~liczba iteracji zależy tylko od $N$. Sieć sortująca jest wyznaczona wyłącznie przez $N$, więc adresy elementów porównywanych w~każdym kroku są publiczne. Zapis i~odczyt decyzji o~zamianach przebiega w~z~góry ustalonej kolejności, a~dane są kopiowane na początek ciągu pod stałymi adresami. Wartości tajne wpływają wyłącznie na bity decyzji i~na treść tablic, przetwarzane prymitywami stałoczasowymi. Wariant jest więc odporny w~modelu MEM, a~zatem także PC.

= Źródła

#bibliography("bibliography.bib", style: "ieee", title: none)

#counter(heading).update(0)
#set heading(numbering: "A.")
#show heading.where(level: 1): it => {
  pagebreak(weak: true)
  it
}

= Pseudokod algorytmów <sec:pseudokod>

Dodatek zawiera pseudokod algorytmów opisanych w~sekcji~#ref(<sec:algorytmy>, supplement: none). Obowiązują prymitywy i~oznaczenia z~tej sekcji.

*Wariant przebiegowy.* @alg:encode i~@alg:decode realizują selekcję "pierwsze $k$ pozycji akceptowanych". Zmienna $j$ jest licznikiem osadzonych lub odczytanych elementów danych. Gdy dane się skończą, odczyt $d[s]$ dotyczy ostatniego elementu tablicy, a~jego wartość jest ignorowana, więc odczyt nigdy nie wychodzi poza tablicę i~nie wymaga rozgałęzienia. Bit $ok$ ma wartość $1$ dokładnie wtedy, gdy osadzono wszystkie $k$ elementów. W~dekoderze, gdy pozycja nie niesie danych, do $d[s]$ zapisywana jest wartość, którą ta komórka już ma. Pozycje akceptowane po pierwszych $k$ pochodzą z~maski i~nie niosą danych.

#figure(
  alg[
    #H[*Wejście:* $d in ZZ_q^k$, $m in W^n$]
    #H[*Wyjście:* $y in W^n$, $ok in {0, 1}$]
    #line(length: 100%, stroke: 0.4pt)
    #L(0)[*jeżeli* $k = 0$ *to zwróć* $(m, 1)$]
    #L(0)[$y arrow.l Zeros(n)$; $j arrow.l 0$]
    #L(0)[*dla* $i = 0, 1, dots, n - 1$ *wykonaj*]
    #L(1)[$h arrow.l not CtEq(k, j)$ #cm[zostały jeszcze dane do osadzenia]]
    #L(1)[$s arrow.l CtSelect(h, j, k - 1)$ #cm[indeks mieści się w tablicy $d$]]
    #L(1)[$v arrow.l d[s]$]
    #L(1)[$u arrow.l CtLt(m[i], q) and h$ #cm[czy w tej pozycji osadzamy dane]]
    #L(1)[$y[i] arrow.l CtSelect(u, v, m[i])$]
    #L(1)[$j arrow.l CtSelect(u, j + 1, j)$]
    #L(0)[$ok arrow.l CtEq(j, k)$]
    #L(0)[*zwróć* $(y, ok)$]
  ],
  caption: [$EncodePcSec(d, m)$],
  kind: "algorithm",
  supplement: [Algorytm],
) <alg:encode>

#figure(
  alg[
    #H[*Wejście:* $y in W^n$, długość danych $k$]
    #H[*Wyjście:* $d in ZZ_q^k$, $ok in {0, 1}$]
    #line(length: 100%, stroke: 0.4pt)
    #L(0)[*jeżeli* $k = 0$ *to zwróć* $(epsilon, 1)$]
    #L(0)[*jeżeli* $n < k$ *to zwróć* $(Zeros(k), 0)$]
    #L(0)[$d arrow.l Zeros(k)$; $j arrow.l 0$]
    #L(0)[*dla* $i = 0, 1, dots, n - 1$ *wykonaj*]
    #L(1)[$a arrow.l CtLt(y[i], q)$ #cm[pozycja zostałaby zaakceptowana]]
    #L(1)[$h arrow.l not CtEq(k, j)$ #cm[w $d$ zostało miejsce]]
    #L(1)[$s arrow.l CtSelect(h, j, k - 1)$]
    #L(1)[$w arrow.l a and h$]
    #L(1)[$d[s] arrow.l CtSelect(w, y[i], d[s])$]
    #L(1)[$j arrow.l CtSelect(w, j + 1, j)$]
    #L(0)[$ok arrow.l CtEq(j, k)$]
    #L(0)[*zwróć* $(d, ok)$]
  ],
  caption: [$DecodePcSec(y, k)$],
  kind: "algorithm",
  supplement: [Algorytm],
) <alg:decode>

*Sieć bitoniczna.* Niech $N = 2^L$. @alg:cmp buduje ciąg komparatorów $Cmp(N)$. Para $(a, b)$ oznacza komparator zapewniający, że klucz na pozycji $a$ nie jest większy od klucza na pozycji $b$. Jest to sieć Batchera @batcher-sorting-networks. Zależy ona wyłącznie od $N$, więc rozgałęzienia w~jej generacji nie zależą od tajnych wartości. Długość ciągu oznaczamy $Cnt(N) = abs(Cmp(N))$ (wartość podano w~sekcji~#ref(<sec:sortowanie>, supplement: none)).

#figure(
  alg[
    #H[*Wejście:* $N = 2^L$]
    #H[*Wyjście:* ciąg komparatorów $C = Cmp(N)$]
    #line(length: 100%, stroke: 0.4pt)
    #L(0)[$C arrow.l epsilon$]
    #L(0)[*dla* $t = 1, dots, L$ *wykonaj* #cm[etapy]]
    #L(1)[*dla* $r = 0, dots, t - 1$ *wykonaj* #cm[kroki etapu]]
    #L(2)[$K arrow.l 2^t$; $J arrow.l 2^(t-1-r)$]
    #L(2)[*dla* $i = 0, dots, N - 1$ *wykonaj*]
    #L(3)[*jeżeli* $i band J = 0$ *to*]
    #L(4)[*jeżeli* $i band K = 0$ *to* dołącz $(i, i + J)$ do $C$]
    #L(4)[*w przeciwnym razie* dołącz $(i + J, i)$ do $C$]
    #L(0)[*zwróć* $C$]
  ],
  caption: [$Cmp(N)$],
  kind: "algorithm",
  supplement: [Algorytm],
) <alg:cmp>

*Klucze i sortowanie.* Kluczem elementu $x_i$ jest bit odrzucenia $not CtLt(x_i, q)$, więc sortowanie niemalejące przenosi elementy akceptowane na początek. @alg:sort sortuje ciąg i~zapisuje transkrypt decyzji o~zamianach, a~@alg:unsort odtwarza z~niego permutację odwrotną. W~wariancie stabilnym ($theta = 1$) klucz jest rozszerzany o~pierwotny indeks elementu, więc komparatory porządkują pary leksykograficznie i~wynik sortowania jest jednoznaczny. Stabilność oznacza, że dla $theta = 1$ elementy o~równych kluczach, czyli wszystkie akceptowane, zachowują pierwotną kolejność, a~to daje zgodność z~selekcją "pierwsze $k$ pozycji akceptowanych" z~@alg:encode i~@alg:decode. Dopełnienie wartościami $4095$ nie psuje tej zgodności, bo dopełnione elementy mają indeksy $gt.eq n$ i~są odrzucane, więc leżą za wszystkimi elementami maski.

#figure(
  alg[
    #H[*Wejście:* $x in W^N$, $N = 2^L$, parametr publiczny $theta in {0, 1}$]
    #H[*Wyjście:* posortowany $x$, transkrypt $T in {0, 1}^(Cnt(N))$]
    #line(length: 100%, stroke: 0.4pt)
    #L(0)[$tau arrow.l (0, 1, dots, N - 1)$; $t arrow.l 0$]
    #L(0)[*dla* kolejnych par $(a, b)$ ciągu $Cmp(N)$ *wykonaj*]
    #L(1)[$r_a arrow.l not CtLt(x[a], q)$; $r_b arrow.l not CtLt(x[b], q)$ #cm[bity odrzucenia]]
    #L(1)[$g arrow.l r_a and not r_b$ #cm[klucz lewy większy od prawego]]
    #L(
      1,
    )[*jeżeli* $theta = 1$ *to* $g arrow.l g or (CtEq(r_a, r_b) and CtLt(tau[b], tau[a]))$ #cm[rozstrzygnięcie remisów]]
    #L(1)[$CtSwap(g, x[a], x[b])$]
    #L(1)[*jeżeli* $theta = 1$ *to* $CtSwap(g, tau[a], tau[b])$]
    #L(1)[$T[t] arrow.l g$; $t arrow.l t + 1$]
    #L(0)[*zwróć* $(x, T)$]
  ],
  caption: [$Sort_theta (x)$],
  kind: "algorithm",
  supplement: [Algorytm],
) <alg:sort>

#figure(
  alg[
    #H[*Wejście:* $x in W^N$, transkrypt $T in {0, 1}^(Cnt(N))$]
    #H[*Wyjście:* $x in W^N$]
    #line(length: 100%, stroke: 0.4pt)
    #L(0)[*dla* $t = Cnt(N) - 1, dots, 1, 0$ *wykonaj*]
    #L(1)[niech $(a, b)$ będzie $t$-tym elementem ciągu $Cmp(N)$]
    #L(1)[$CtSwap(T[t], x[a], x[b])$]
    #L(0)[*zwróć* $x$]
  ],
  caption: [$Unsort(x, T)$],
  kind: "algorithm",
  supplement: [Algorytm],
) <alg:unsort>

*Kodowanie i dekodowanie.* Maska jest dopełniana do długości $N$ wartościami $4095 gt.eq q$ (pozycjami odrzucanymi), które po sortowaniu leżą za wszystkimi akceptowanymi i~przy powodzeniu nie otrzymują danych (@alg:encmem, @alg:decmem). Dekoder zeruje odrzucane elementy, aby przy $ok = 0$ zwrócony ciąg nie zawierał wartości spoza $ZZ_q$.

#figure(
  alg[
    #H[*Wejście:* $d in ZZ_q^k$, $m in W^n$, $theta in {0, 1}$]
    #H[*Wyjście:* $y in W^n$, $ok in {0, 1}$]
    #line(length: 100%, stroke: 0.4pt)
    #L(0)[*jeżeli* $k = 0$ *to zwróć* $(m, 1)$]
    #L(0)[*jeżeli* $n < k$ *to zwróć* $(m, 0)$]
    #L(0)[$N arrow.l 2^(ceil(log_2 n))$; $x arrow.l (m_0, dots, m_(n-1), 4095, dots, 4095) in W^N$]
    #L(0)[$(x, T) arrow.l Sort_theta (x)$]
    #L(0)[$ok arrow.l CtLt(x[k - 1], q)$ #cm[$k$-ty element jest akceptowany]]
    #L(0)[$x[0..k) arrow.l d$ #cm[nadpisanie początku danymi]]
    #L(0)[$x arrow.l Unsort(x, T)$]
    #L(0)[*zwróć* $(x[0..n), ok)$]
  ],
  caption: [$EncodeMemSec_theta (d, m)$],
  kind: "algorithm",
  supplement: [Algorytm],
) <alg:encmem>

#figure(
  alg[
    #H[*Wejście:* $y in W^n$, długość danych $k$, $theta in {0, 1}$]
    #H[*Wyjście:* $d in ZZ_q^k$, $ok in {0, 1}$]
    #line(length: 100%, stroke: 0.4pt)
    #L(0)[*jeżeli* $k = 0$ *to zwróć* $(epsilon, 1)$]
    #L(0)[*jeżeli* $n < k$ *to zwróć* $(Zeros(k), 0)$]
    #L(0)[$N arrow.l 2^(ceil(log_2 n))$; $x arrow.l (y_0, dots, y_(n-1), 4095, dots, 4095) in W^N$]
    #L(0)[$(x, T) arrow.l Sort_theta (x)$ #cm[transkrypt jest ignorowany]]
    #L(0)[$ok arrow.l CtLt(x[k - 1], q)$]
    #L(0)[*dla* $j = 0, dots, k - 1$ *wykonaj* $d[j] arrow.l CtSelect(CtLt(x[j], q), x[j], 0)$]
    #L(0)[*zwróć* $(d, ok)$]
  ],
  caption: [$DecodeMemSec_theta (y, k)$],
  kind: "algorithm",
  supplement: [Algorytm],
) <alg:decmem>

= Dowody twierdzenia 1 i wniosku 1 <sec:dowod>

Nazwy twierdzeń Lean pod lematami pochodzą z~repozytorium #link("https://github.com/Le-Maz/pq-pake"). Lematy~1--3 opisują osadzanie i~odczyt, lemat~4 własności schematu $"Enc"_sigma$, lematy~5--6 zliczają pary $(d, m)$ i~maski z~niepowodzeniem, a~lemat~7 i~twierdzenie~1 zamieniają liczności na prawdopodobieństwa. Wszędzie $sigma$ jest dowolną selekcją, a~$p = (p_0, dots, p_(k-1))$ ciągiem pozycji.

*Własności osadzania i odczytu.*

#lemma(1, title: [wartości osadzenia])[
  Jeśli pozycje $p_0, dots, p_(k-1)$ są parami różne, to dla $d in ZZ_q^k$ i~$m in W^n$
  $ (Emb_p (d, m))_(p_j) = d_j quad (j = 0, dots, k - 1), quad (Emb_p (d, m))_i = m_i quad (i in.not im(p)). $

  #lean("embed_get_of_mem, embed_get_of_notMem")
]

#proof[
  Osadzenie powstaje z~$k$ kolejnych zapisów, a~zapis o~numerze $j$ zmienia wyłącznie pozycję $p_j$. Pozycja $i in.not im(p)$ nie jest więc zmieniana nigdy. Pozycja $p_j$ dostaje wartość $d_j$ w~zapisie $j$, a~późniejsze zapisy dotyczą pozycji $p_(j') != p_j$, bo pozycje są parami różne, więc $d_j$ zostaje do końca. Formalnie jest to indukcja po liczbie wykonanych zapisów.
]

#lemma(2, title: [zachowanie wzorca])[
  Jeśli pozycje $p_j$ są parami różne i~$alpha_(p_j)(m) = 1$ dla każdego $j$, to $alpha(Emb_p (d, m)) = alpha(m)$.

  #lean("pattern_embed")
]

#proof[
  Niech $y = Emb_p (d, m)$. Dla $i in.not im(p)$ z~lematu~1 jest $y_i = m_i$, więc $alpha_i (y) = alpha_i (m)$. Dla $i = p_j$ jest $y_i = d_j < q$, więc $alpha_i (y) = 1 = alpha_i (m)$ z~założenia.
]

#lemma(3, title: [nadpisywanie i odczyt])[
  Niech pozycje $p_j$ będą parami różne. Wtedy:

  + $Emb_p (d, Emb_p (e, m)) = Emb_p (d, m)$ dla $d, e in ZZ_q^k$ i~$m in W^n$,
  + $Rd_p (Emb_p (e, m)) = e$,
  + jeśli $y_(p_j) < q$ dla każdego $j$, to $Emb_p (Rd_p (y), y) = y$.

  #lean("embed_embed, embed_self, readOut_get")
]

#proof[
  Ciągi z~$W^n$ są równe, gdy zgadzają się na każdej współrzędnej, a~współrzędne obliczamy lematem~1.

  (a) Na pozycji $p_j$ obie strony mają wartość $d_j$. Na pozycji $i in.not im(p)$ lewa strona równa się $(Emb_p (e, m))_i = m_i$, tak jak prawa.

  (b) Współrzędna $j$ jest równa $e_j mod q = e_j$, bo $e_j < q$.

  (c) Na pozycji $p_j$ lewa strona równa się $y_(p_j) mod q = y_(p_j)$, bo $y_(p_j) < q$. Poza $im(p)$ obie strony równają się $y_i$.
]

*Własności schematu.*

#lemma(4, title: [własności $"Enc"_sigma$])[
  Niech $d in ZZ_q^k$ i~$m in W^n$.

  - (a) $"Enc"_sigma (d, m) = bot$ wtedy i~tylko wtedy, gdy $wt(alpha(m)) < k$.
  - (b) Jeśli $"Enc"_sigma (d, m) = y != bot$, to $p = sigma(alpha(m)) != bot$ i~$y = Emb_p (d, m)$.
  - (c) W~przypadku (b) jest $alpha(y) = alpha(m)$, więc $y in M_k$.
  - (d) W~przypadku (b), jeśli $sigma(alpha(y)) = p'$, to $sigma(alpha(m)) = p'$ i~$y = Emb_(p') (d, m)$.
  - (e) W~przypadku (d) jest $d = Rd_(p') (y)$. W~szczególności $"Dec"_sigma ("Enc"_sigma (d, m)) = d$.

  #lean(
    "encode_eq_none_iff, encode_eq_some, exists_of_encode_eq_some, count_of_encode_eq_some, encode_eq_some_unique, eq_readOut_of_encode",
  )
]

#proof[
  (a) Z~definicji $"Enc"_sigma (d, m) = bot$ wtedy i~tylko wtedy, gdy $sigma(alpha(m)) = bot$, a~to z~(S3) zachodzi dokładnie wtedy, gdy $wt(alpha(m)) < k$.

  (b) Wynik różny od $bot$ oznacza $sigma(alpha(m)) = p != bot$, a~wtedy z~definicji $y = Emb_p (d, m)$.

  (c) Pozycje $p_j$ są parami różne (S1) i~akceptowane we wzorcu maski (S2), więc z~lematu~2 jest $alpha(y) = alpha(m)$. Z~(a) mamy $wt(alpha(m)) >= k$, więc $wt(alpha(y)) >= k$.

  (d) Z~(c) jest $alpha(y) = alpha(m)$, a~$sigma$ zależy tylko od wzorca, więc $sigma(alpha(m)) = sigma(alpha(y)) = p'$. Wtedy (b) daje $y = Emb_(p') (d, m)$.

  (e) Z~(d) i~lematu~3(b) jest $Rd_(p') (y) = Rd_(p') (Emb_(p') (d, m)) = d$. Z~(c) i~(S3) selekcja $sigma(alpha(y))$ jest różna od $bot$, więc dekoder zwraca $Rd_(p') (y)$ dla $p' = sigma(alpha(y))$, czyli $d$.
]

*Zliczanie.*

#lemma(5, title: [przeciwobraz])[
  Niech $y in W^n$.

  + Jeśli $y in.not M_k$, to nie istnieje para $(d, m)$, dla której $"Enc"_sigma (d, m) = y$.
  + Jeśli $y in M_k$, to $p = sigma(alpha(y)) != bot$ i~każda para $(d, m)$ z~$"Enc"_sigma (d, m) = y$ ma $d = hat(d)$, gdzie $hat(d) = Rd_p (y)$.
  + Jeśli $y in M_k$, to $abs({m in W^n : "Enc"_sigma (hat(d), m) = y}) = q^k$.

  Zatem dla $y in M_k$ istnieje dokładnie $q^k$ par $(d, m)$ dających wynik $y$.

  #lean("encode_pmf_some")
]

#proof[
  Punkt 1 wynika z~lematu~4(c).

  Punkt 2. Z~(S3) jest $p != bot$, bo $wt(alpha(y)) >= k$. Jeśli $"Enc"_sigma (d, m) = y$, to z~lematu~4(e) jest $d = Rd_p (y) = hat(d)$.

  Punkt 3. Niech $A = {m in W^n : "Enc"_sigma (hat(d), m) = y}$. Z~(S2) pozycje $p_j$ są akceptowane w~$y$, więc $y_(p_j) < q$. Pokażemy, że $e arrow.r.bar Emb_p (e, y)$ jest bijekcją z~$ZZ_q^k$ na~$A$ z~odwrotnością $m arrow.r.bar Rd_p (m)$.

  _Obraz leży w~$A$._ Z~lematu~2 jest $alpha(Emb_p (e, y)) = alpha(y)$, więc selekcja dla $Emb_p (e, y)$ to znowu $p$. Stąd
  $ "Enc"_sigma (hat(d), Emb_p (e, y)) = Emb_p (hat(d), Emb_p (e, y)) = Emb_p (hat(d), y) = y, $
  gdzie druga równość to lemat~3(a), a~trzecia lemat~3(c) dla $hat(d) = Rd_p (y)$.

  _Odczyt odwraca osadzenie._ $Rd_p (Emb_p (e, y)) = e$ z~lematu~3(b), więc odwzorowanie jest różnowartościowe.

  _Osadzenie odwraca odczyt._ Niech $m in A$. Z~lematu~4(d) dla $"Enc"_sigma (hat(d), m) = y$ jest $sigma(alpha(m)) = p$ i~$y = Emb_p (hat(d), m)$. Z~(S2) pozycje $p_j$ są akceptowane w~$m$, więc z~lematu~3(c) jest $Emb_p (Rd_p (m), m) = m$. Zatem
  $ Emb_p (Rd_p (m), y) = Emb_p (Rd_p (m), Emb_p (hat(d), m)) = Emb_p (Rd_p (m), m) = m, $
  gdzie druga równość to lemat~3(a). Odwzorowanie jest więc na~$A$.

  Stąd $abs(A) = abs(ZZ_q^k) = q^k$. Ostatnie zdanie lematu wynika z~punktów 2 i~3.
]

#lemma(6, title: [maski z niepowodzeniem])[
  $ abs({m in W^n : wt(alpha(m)) < k}) = sum_(t=0)^(k-1) binom(n, t) q^t (2^b - q)^(n - t). $

  #lean("count_pattern, card_acceptedSet_fiber, card_fun_acceptedSet_lt, card_pattern_count_lt_nat")
]

#proof[
  Ciąg $m in W^n$ utożsamiamy z~funkcją ${0, dots, n - 1} arrow W$. Dla zbioru $S subset.eq {0, dots, n - 1}$ niech $A(S)$ będzie zbiorem masek, których zbiorem pozycji akceptowanych jest dokładnie $S$. Dla $m in A(S)$ jest $wt(alpha(m)) = abs(S)$.

  W~$W$ jest $q$ wartości mniejszych od $q$ i~$2^b - q$ wartości niemniejszych. Maska należy do $A(S)$, gdy każda pozycja z~$S$ ma wartość mniejszą od $q$, a~każda spoza $S$ niemniejszą, a~wartości na różnych pozycjach wybieramy niezależnie. Zatem $abs(A(S)) = q^(abs(S)) (2^b - q)^(n - abs(S))$.

  Zbiór masek z~$wt(alpha(m)) < k$ jest rozłączną sumą zbiorów $A(S)$ po~$S$ takich, że $abs(S) < k$. Podzbiorów o~mocy $t$ jest $binom(n, t)$, co daje podaną sumę.
]

*Rozkład wyniku.*

#lemma(7, title: [wzór na rozkład])[
  Niech $d$ i~$m$ będą niezależnymi zmiennymi losowymi o~rozkładzie jednostajnym odpowiednio na $ZZ_q^k$ i~$W^n$, a~$Y = "Enc"_sigma (d, m)$. Dla każdego $r in W^n union {bot}$
  $ Pr[Y = r] = sum_(x in ZZ_q^k) 1 / q^k dot 1 / 2^(b n) dot abs({m in W^n : "Enc"_sigma (x, m) = r}). $

  #lean("encode_pmf_apply")
]

#proof[
  Każda para $(x, m)$ ma prawdopodobieństwo $1 / (q^k dot 2^(b n))$, a~zdarzenie $Y = r$ jest sumą po~parach z~$"Enc"_sigma (x, m) = r$.
]

*Dowód twierdzenia 1.*

#proof[
  _Punkt 1._ Z~lematu~4(a) zbiór ${m : "Enc"_sigma (x, m) = bot}$ jest dla każdego $x$ równy ${m : wt(alpha(m)) < k}$, a~jego moc podaje lemat~6. W~sumie z~lematu~7 jest $q^k$ jednakowych składników, więc czynnik $1 / q^k$ się skraca i~zostaje $delta$.

  _Punkt 3._ Z~lematu~5(1) żaden składnik sumy z~lematu~7 nie jest niezerowy.

  _Punkt 2._ Z~lematu~5(2) niezerowy może być tylko składnik dla $x = hat(d)$, a~z~lematu~5(3) ma on $q^k$ masek. Z~lematu~7
  $ Pr[Y = y] = 1 / q^k dot 1 / 2^(b n) dot q^k = 2^(-b n). $
]

*Odległość wariacyjna.*

Lematy~8--10 opisują rozkład jednostajny $Q$, odsetek masek z~niepowodzeniem i~ogólny rachunek odległości wariacyjnej na $V union {bot}$. Punkt~1 wniosku~1 jest sformalizowany w~Lean, a~punkty 2--4 nie.

#lemma(8, title: [rozkład jednostajny jako rozkład na $W^n union {bot}$])[
  Niech $Q$ będzie rozkładem jednostajnym na $W^n$, traktowanym jako rozkład na $W^n union {bot}$. Wtedy $Q(bot) = 0$ i~$Q(y) = 2^(-b n)$ dla każdego $y in W^n$.

  #lean("uniformMasks_none, uniformMasks_some")
]

#proof[
  Z~definicji $Q(bot) = 0$, a~$abs(W^n) = 2^(b n)$.
]

#lemma(9, title: [odsetek masek z niepowodzeniem])[
  $ abs({m in W^n : wt(alpha(m)) < k}) dot 2^(-b n) = delta. $

  #lean("card_pattern_count_lt_div, card_pattern_count_lt_nat")
]

#proof[
  Wynika z~lematu~6 po~pomnożeniu przez $2^(-b n)$.
]

#lemma(10, title: [odległość wariacyjna na $V union {bot}$])[
  Niech $V$ będzie zbiorem skończonym, $P$ i~$U$ rozkładami na $V union {bot}$, $E subset.eq V$ oraz $a, f in RR$, przy czym $a gt.eq 0$. Jeśli

  - $P(bot) = f$ i~$U(bot) = 0$,
  - $P(y) = 0$ dla $y in E$ i~$P(y) = a$ dla $y in V without E$,
  - $U(y) = a$ dla każdego $y in V$,
  - $abs(E) dot a = f$,

  to $TV(P, U) = f$.

  #lean("tvDistance_option_of_masses")
]

#proof[
  W~sumie $1 / 2 sum_x abs(P(x) - U(x))$ każdy $y in E$ wnosi $a$, każdy $y in V without E$ zero, a~$bot$ wnosi $f$. Razem jest to $abs(E) dot a + f = 2 f$, więc $TV(P, U) = f$.
]

*Dowód wniosku 1.*

#proof[
  _Punkt 1._ Stosujemy lemat~10 dla $V = W^n$, $P = P_Y$, $U = Q$, $E = W^n without M_k = {y : wt(alpha(y)) < k}$, $a = 2^(-b n)$ i~$f = delta$. Założenia lematu są spełnione:

  - $a gt.eq 0$ jest oczywiste,
  - $P_Y (bot) = delta$ z~twierdzenia~1 (punkt~1), a~$Q(bot) = 0$ z~lematu~8,
  - $P_Y (y) = 0$ dla $y in E$ z~twierdzenia~1 (punkt~3) i~$P_Y (y) = 2^(-b n) = a$ dla $y in V without E = M_k$ z~twierdzenia~1 (punkt~2),
  - $Q(y) = a$ dla $y in V$ z~lematu~8,
  - $abs(E) dot a = delta = f$ z~lematu~9.

  Zatem $TV(P_Y, Q) = delta$.

  #lean("Selection.tvDistance_encode_pmf_uniform")

  _Postać sumy._ Wyraz sumy z~lematu~6 podzielony przez $2^(b n)$ równa się $(q / 2^b)^t (1 - q / 2^b)^(n - t)$. Ten rachunek nie jest sformalizowany: Lean dowodzi równości z~$delta$ w~postaci z~lematu~6.

  _Punkty 2 i~3._ Z~punktów 2 i~3 twierdzenia~1 jest $Pr[B = 1] = sum_(y in M_k) Pr[Y = y] = abs(M_k) dot 2^(-b n)$, a~z~punktu 1 jest $Pr[B = 1] = 1 - Pr[Y = bot] = 1 - delta$. Dla $y in M_k$ jest więc $P(y) = 2^(-b n) / Pr[B = 1] = 1 / abs(M_k)$, a~dla $y in.not M_k$ jest $P(y) = 0$.

  _Punkt 4._ Dla $y in M_k$ jest $P(y) = 1 / abs(M_k) gt.eq 2^(-b n) = Q(y)$, a~dla $y in.not M_k$ jest $P(y) = 0$. Z~punktu 2 jest $delta = 1 - abs(M_k) / 2^(b n) = Q(W^n without M_k)$. Dla $A = M_k$ jest $P(A) - Q(A) = delta$, więc $TV(P, Q) gt.eq delta$. Dla dowolnego $A$ różnica $P - Q$ jest nieujemna na $M_k$, a~$Q - P$ niedodatnia na $M_k$, więc
  $ P(A) - Q(A) lt.eq sum_(y in M_k) (P(y) - Q(y)) = delta, quad Q(A) - P(A) lt.eq Q(W^n without M_k) = delta. $
  Zatem $TV(P, Q) = delta$.
]
