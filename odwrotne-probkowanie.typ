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

== Motywacja

Zadanie ukrywania struktury danych z~ciała $ZZ_q$ w~ciągu nieodróżnialnym od losowego ma już rozwiązanie w~literaturze: algorytm Kemeleon @irtf-cfrg-kemeleon-02, rozwijany w~grupie CFRG. Metoda z~tego dokumentu jest podejściem alternatywnym, inspirowanym próbkowaniem z~odrzuceniem (ang. _rejection sampling_).

Próbkowanie z~odrzuceniem zamienia jednostajny ciąg liczb 12-bitowych, czyli elementów zbioru $W = {0, 1, dots, 2^12 - 1}$, w~jednostajny ciąg elementów $ZZ_q$, gdzie $q = 3329$ jest modułem ML-KEM. Liczby mniejsze od $q$ są akceptowane, a~pozostałe, z~przedziału $[q, 4095]$, odrzucane.

Dokument opisuje zadanie odwrotne: elementy $ZZ_q$ o~rozkładzie jednostajnym, na przykład współczynniki wielomianów w~kluczu publicznym ML-KEM, trzeba osadzić w~ciągu liczb 12-bitowych nieodróżnialnym od jednostajnego ciągu z~$W$. Zapis każdego elementu na 12 bitach się nie nadaje: w~ciągu nigdy nie byłoby wartości $gt.eq q$, a~w~ciągu jednostajnym stanowią one ułamek $1 - q / 4096$.

== Idea

Procedura korzysta z~_maski_ $m in W^n$, czyli ciągu losowych liczb 12-bitowych. Dane są wpisywane na pewnych pozycjach, które próbkowanie z~odrzuceniem zaakceptowałoby w~masce, a~pozostałe pozycje są kopiowane z~maski bez zmian. Wynik ma więc ten sam wzorzec akceptacji co maska, a~dekoder odtwarza pozycje danych wyłącznie z~tego wzorca.

Sekcja~#ref(<sec:koncepcja>, supplement: none) opisuje koncepcję abstrakcyjnie, z~przykładem i~dowodem rozkładu wyniku. Sekcja~#ref(<sec:algorytmy>, supplement: none) podaje dwa warianty realizacji:

- wariant przebiegowy: dane trafiają na pierwsze $k$ pozycji akceptowanych, w~jednym przebiegu po ciągu,
- wariant z~sortowaniem: pozycje wyznacza sieć sortująca, co daje stały wzorzec dostępów do pamięci kosztem większej złożoności.

Rozkład wyniku zależy tylko od kilku cech wyboru pozycji, więc oba warianty mają taką samą jakość statystyczną. Osadzenie jest możliwe tylko wtedy, gdy maska zawiera co najmniej $k$ pozycji akceptowanych. W~przeciwnym razie algorytm zwraca bit powodzenia $0$, a~wywołujący musi użyć nowej maski.

== Model bezpieczeństwa

Dane $d$, maska $m$ i~wynik $y$ są tajne. Publiczne są wyłącznie długości $n = |m|$, $k = |d|$ i~parametry wariantu. Rozważa się dwa modele odporności.

- *Model PC* (ang. _program counter_) @pc-sec: ciąg wykonywanych instrukcji, w~tym rozgałęzienia i~liczba iteracji pętli, nie zależy od tajnych wartości.
- *Model MEM*: spełniony jest model PC, a~dodatkowo adresy wszystkich dostępów do pamięci nie zależą od tajnych wartości. Chroni to przed atakami przez pamięć podręczną.

Wariant przebiegowy jest odporny w~modelu PC, a~wariant z~sortowaniem w~modelu MEM (sekcja~#ref(<sec:bezpieczenstwo>, supplement: none)).

= Koncepcja <sec:koncepcja>

Rozkład wyniku zależy tylko od kilku cech wyboru pozycji na dane, więc to one stanowią istotę metody. Algorytmy z~sekcji~#ref(<sec:algorytmy>, supplement: none) są sposobami jej realizacji.

== Oznaczenia pojęciowe

Niech $W = {0, 1, dots, 2^b - 1}$ i~$q lt.eq 2^b$. W~ML-KEM jest $b = 12$ i~$q = 3329$, a~w~przykładzie poniżej $b = 3$ i~$q = 5$. Dowody nie korzystają z~konkretnych wartości $b$ i~$q$.

Pozycję $i$ ciągu $x in W^n$ nazywa się _akceptowaną_, gdy $x_i < q$, a~w~przeciwnym razie _odrzucaną_. _Wzorcem akceptacji_ ciągu $x$ jest wektor $alpha(x) in {0, 1}^n$, w~którym $alpha_i (x) = 1$ wtedy i~tylko wtedy, gdy $x_i < q$. Liczbę jedynek w~$alpha$ oznacza się $wt(alpha)$, a~przez $NonRej(x)$ podciąg elementów akceptowanych, w~kolejności występowania (wyjście próbkowania z~odrzuceniem). Dla ustalonego $k$ niech
$ M_k = {x in W^n : wt(alpha(x)) gt.eq k}. $

Dla rozkładów $P$ i~$Q$ na zbiorze skończonym $X$ odległością wariacyjną (TV, ang. _total variation_) jest
$ TV(P, Q) = max_(A subset.eq X) abs(P(A) - Q(A)). $

== Selekcja i schemat osadzania

#env("Definicja 1", title: [selekcja])[
  _Selekcją_ nazywa się funkcję $sigma$, która wzorcowi $alpha in {0, 1}^n$ przypisuje albo symbol $bot$, albo ciąg $(p_0, dots, p_(k-1))$ parami różnych pozycji, takich że $alpha_(p_j) = 1$ dla każdego $j$. Selekcja spełnia dwa warunki:

  - (S1) wartość $sigma(alpha)$ zależy wyłącznie od wzorca $alpha$, a~nie od wartości elementów maski,
  - (S2) $sigma(alpha) = bot$ wtedy i~tylko wtedy, gdy $wt(alpha) < k$.
]

Dla selekcji $sigma$ określa się schemat $"Enc"_sigma (d, m)$ i~dekoder $"Dec"_sigma (y)$.

- $"Enc"_sigma (d, m)$: niech $P = sigma(alpha(m))$. Jeśli $P = bot$, schemat zwraca $(m, 0)$. W~przeciwnym razie zwraca $(y, 1)$, gdzie $y_(p_j) = d_j$ dla $j = 0, dots, k - 1$, a~$y_i = m_i$ dla pozostałych pozycji.
- $"Dec"_sigma (y)$: niech $(p_0, dots, p_(k-1)) = sigma(alpha(y))$. Dekoder zwraca $(y_(p_0), dots, y_(p_(k-1)))$.

Wszystkie poniższe stwierdzenia dotyczą zdarzenia $ok = 1$. Koncepcja opiera się na czterech cechach:

+ pozycje na dane wybiera się wyłącznie na podstawie wzorca akceptacji maski (S1),
+ dane są mniejsze od $q$ i~trafiają na pozycje akceptowane, a~reszta jest kopiowana z~maski, więc wzorzec akceptacji wyniku jest taki sam jak maski,
+ wybrane pozycje są parami różne,
+ osadzenie zawodzi dokładnie wtedy, gdy pozycji akceptowanych jest mniej niż $k$ (S2).

Pierwsza cecha pozwala dekoderowi odtworzyć pozycje danych z~samego $y$, trzecia daje jednakową liczbę przeciwobrazów każdego wyniku, a~czwarta opisuje błąd kodowania. Sposób wyboru pozycji spośród akceptowanych jest dowolny, byleby spełniał (S1) i~(S2).

== Przykład

Niech $b = 3$, $q = 5$, $n = 6$, $k = 3$, a~$sigma$ wybiera pierwsze $k$ pozycji akceptowanych. Dane to $d = (3, 0, 4) in ZZ_5^3$, a~maska to $m = (6, 2, 7, 4, 1, 5)$.

#align(center, table(
  columns: 7,
  align: center,
  stroke: 0.5pt,
  inset: 5pt,
  [$i$], [0], [1], [2], [3], [4], [5],
  [$m_i$], [6], [2], [7], [4], [1], [5],
  [$alpha_i (m)$], [0], [1], [0], [1], [1], [0],
  [$y_i$], [6], [3], [7], [0], [4], [5],
))

Wzorzec $alpha(m) = (0, 1, 0, 1, 1, 0)$ ma $wt = 3 gt.eq k$, więc $P = (1, 3, 4)$. Wpisanie $d$ na te pozycje daje $y = (6, 3, 7, 0, 4, 5)$ o~tym samym wzorcu akceptacji. Dekoder wyznacza te same pozycje i~czyta $(3, 0, 4) = d$. Dla maski $m' = (6, 2, 7, 4, 5, 7)$ jest $wt(alpha(m')) = 2 < 3$, więc schemat zwraca $ok = 0$.

_Rozkład w przykładzie._ Pozycje są akceptowane niezależnie z~prawdopodobieństwem $p = 5 / 8$, więc
$ abs(M_3) = sum_(t=3)^6 binom(6, t) 5^t 3^(6-t) = 223750, $
przy $8^6 = 262144$ wszystkich masek. Dla każdego $y in M_3$ istnieje $5^3 = 125$ par $(d, m)$ dających ten wynik: dane są wyznaczone jednoznacznie, a~maska ma dowolną wartość z~$ZZ_5$ na każdej z~pozycji $P$. Wynik jest więc jednostajny na~$M_3$, a~jego odległość od rozkładu jednostajnego na~$W^6$ wynosi $1 - 223750 / 262144 approx 0.146$. Uogólnia to poniższe twierdzenie.

== Dowód rozkładu wyniku

#lemma(1, title: [zachowanie wzorca])[
  Jeśli $"Enc"_sigma (d, m) = (y, 1)$, to $alpha(y) = alpha(m)$. W~konsekwencji $sigma(alpha(y)) = sigma(alpha(m))$ oraz $"Dec"_sigma (y) = d$.
]

#proof[
  Niech $P = sigma(alpha(m)) = (p_0, dots, p_(k-1))$. Poza pozycjami $p_j$ zachodzi $y_i = m_i$, więc $alpha_i (y) = alpha_i (m)$. Na pozycji $p_j$ jest $alpha_(p_j)(m) = 1$ z~definicji selekcji oraz $y_(p_j) = d_j < q$, więc $alpha_(p_j)(y) = 1$. Zatem $alpha(y) = alpha(m)$. Z~(S1) selekcja dla $y$ daje ten sam ciąg $P$, więc dekoder czyta $y_(p_j) = d_j$.
]

#lemma(2, title: [przeciwobraz])[
  Dla każdego $y in M_k$ istnieje dokładnie $q^k$ par $(d, m) in ZZ_q^k times W^n$ takich, że $"Enc"_sigma (d, m) = (y, 1)$. Dla $y in.not M_k$ nie istnieje żadna taka para.
]

#proof[
  Z~(S2) wynika, że $"Enc"_sigma (d, m) = (dot, 1)$ wtedy i~tylko wtedy, gdy $m in M_k$, a~z~lematu~1 wtedy także $y in M_k$. Dla $y in.not M_k$ nie ma więc żadnej pary.

  Niech $y in M_k$ i~$P = sigma(alpha(y)) = (p_0, dots, p_(k-1))$. Jeśli $"Enc"_sigma (d, m) = (y, 1)$, to z~lematu~1 selekcja dla $m$ daje ten sam $P$, a~z~definicji schematu $d_j = y_(p_j)$ oraz $m_i = y_i$ dla $i in.not P$. Wartość $m_(p_j)$ jest dowolnym elementem $ZZ_q$, bo $alpha_(p_j)(m) = 1$.

  Odwrotnie, niech $d_j = y_(p_j) in ZZ_q$ (bo $alpha_(p_j)(y) = 1$), a~$m$ zgadza się z~$y$ poza pozycjami $P$ i~przyjmuje na nich dowolne wartości z~$ZZ_q$. Wtedy $alpha(m) = alpha(y)$, więc z~(S1) selekcja dla $m$ daje $P$. Schemat wpisuje $d_j$ na pozycje $p_j$ i~kopiuje resztę maski, więc wynikiem jest $y$.

  Dane $d$ są wyznaczone jednoznacznie przez $y$, a~pozycje $p_j$ są parami różne, więc maskę można wybrać na $q^k$ sposobów.
]

#theorem(1, title: [rozkład wyniku])[
  Niech $d$ i~$m$ będą niezależnymi zmiennymi losowymi o~rozkładzie jednostajnym odpowiednio na $ZZ_q^k$ i~$W^n$, a~$(Y, B) = "Enc"_sigma (d, m)$ dla dowolnej selekcji $sigma$. Wtedy:

  1. $Pr[B = 1] = abs(M_k) / 2^(b n)$,
  2. przy warunku $B = 1$ zmienna $Y$ ma rozkład jednostajny na $M_k$,
  3. jeśli $P$ jest rozkładem $Y$ przy warunku $B = 1$, a~$Q$ rozkładem jednostajnym na $W^n$, to
    $ TV(P, Q) = 1 - abs(M_k) / 2^(b n) = sum_(t=0)^(k-1) binom(n, t) p^t (1 - p)^(n - t), quad p = q / 2^b. $
]

#proof[
  _Punkt 1._ Z~(S2) wynika, że $B = 1$ wtedy i~tylko wtedy, gdy $m in M_k$, a~maska jest jednostajna na $W^n$.

  _Punkt 2._ Para $(d, m)$ ma rozkład jednostajny na zbiorze o~mocy $q^k dot 2^(b n)$. Z~lematu~2 dla każdego $y in M_k$
  $ Pr[(Y, B) = (y, 1)] = q^k / (q^k dot 2^(b n)) = 2^(-b n), $
  co nie zależy od $y$. Po podzieleniu przez $Pr[B = 1]$ otrzymuje się $Pr[Y = y | B = 1] = 1 / abs(M_k)$.

  _Punkt 3._ Dla $y in M_k$ jest $P(y) = 1 / abs(M_k) gt.eq 2^(-b n) = Q(y)$, a~dla $y in.not M_k$ jest $P(y) = 0$. Niech $delta = 1 - abs(M_k) / 2^(b n) = Q(W^n without M_k)$. Dla $A = M_k$ jest $P(A) - Q(A) = delta$, więc $TV(P, Q) gt.eq delta$. Dla dowolnego $A$ różnica $P - Q$ jest nieujemna na $M_k$, a~$Q - P$ niedodatnia na $M_k$, więc
  $ P(A) - Q(A) lt.eq sum_(y in M_k) (P(y) - Q(y)) = delta, quad Q(A) - P(A) lt.eq Q(W^n without M_k) = delta. $
  Zatem $TV(P, Q) = delta$.

  _Postać sumy._ W~jednostajnej masce każda pozycja jest akceptowana niezależnie z~prawdopodobieństwem $p = q / 2^b$, więc liczba pozycji akceptowanych ma rozkład $Bin(n, p)$, a~$delta$ jest prawdopodobieństwem, że jest ich mniej niż $k$.
]

Kolejność i~wybór konkretnych pozycji akceptowanych wpływają tylko na to, jak dekoder odczytuje dane, a~nie na rozkład wyniku. Gdyby $sigma$ zależała od wartości elementów maski, a~nie tylko od wzorca, lemat~1 przestałby zachodzić.

*Wniosek praktyczny.* Parametry $n$ i~$k$ należy dobrać tak, aby $TV(P, Q)$ było pomijalne. Można też losować nową maskę po każdym niepowodzeniu. Wtedy wynik ma dokładnie rozkład jednostajny na $M_k$.

= Algorytmy realizujące koncept <sec:algorytmy>

== Oznaczenia i specyfikacja

Ciągi są indeksowane od zera, $|x|$ oznacza długość $x$, $epsilon$ ciąg pusty, a~$Zeros(n)$ ciąg $n$ zer. Dla algorytmów $b = 12$, a~$c_i (x) = abs(NonRej(x[0..i)))$ jest liczbą pozycji akceptowanych wśród pierwszych $i$ elementów $x$.

Zakłada się, że poniższe prymitywy działają w~stałym czasie, bez rozgałęzień zależnych od argumentów i~z~adresami dostępów niezależnymi od argumentów:

- $CtLt(a, b)$ i~$CtEq(a, b)$ zwracają $1$, gdy odpowiednio $a < b$ i~$a = b$, a~w~przeciwnym razie $0$,
- $CtSelect(c, x, y)$ zwraca $x$, gdy $c = 1$, a~w~przeciwnym razie $y$,
- $CtSwap(c, x, y)$ zamienia $x$ i~$y$, gdy $c = 1$. Obie zmienne są zawsze odczytywane i~zapisywane.

Algorytmy $EncodePcSec$ i~$EncodeMemSec_theta$ przyjmują $d in ZZ_q^k$ i~$m in W^n$ i~zwracają $(y, ok)$, gdzie $y in W^n$, a~$ok in {0, 1}$ jest bitem powodzenia. Algorytmy $DecodePcSec$ i~$DecodeMemSec_theta$ przyjmują $y in W^n$ i~$k$ i~zwracają $(d, ok)$. Gdy $ok = 0$, zwrócony ciąg jest bezużyteczny i~musi zostać odrzucony. Parametr publiczny $theta in {0, 1}$ wybiera wariant sieci sortującej (niestabilny dla $theta = 0$, stabilny dla $theta = 1$) i~musi być taki sam w~koderze i~dekoderze.

== Wariant przebiegowy

Algorytmy $EncodePcSec$ (@alg:encode) i~$DecodePcSec$ (@alg:decode) realizują selekcję "pierwsze $k$ pozycji akceptowanych" jednym przebiegiem po ciągu. Zmienna $j$ jest licznikiem osadzonych lub odczytanych elementów danych.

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

*Osadzanie.* Bit $h$ wskazuje, czy zostały jeszcze dane do osadzenia, a~bit $u$, czy bieżąca pozycja ma zostać nadpisana daną: tylko gdy $m[i] < q$ i~$h = 1$. W~przeciwnym razie zostaje wartość maski. Gdy dane się skończą, odczyt $d[s]$ dotyczy ostatniego elementu tablicy i~jego wartość jest ignorowana, więc odczyt nigdy nie wychodzi poza tablicę i~nie wymaga rozgałęzienia. Bit $ok$ ma wartość $1$ dokładnie wtedy, gdy osadzono wszystkie $k$ elementów.

*Odczyt.* Dekoder dla każdej pozycji sprawdza, czy zostałaby zaakceptowana. Jeśli tak i~w~$d$ jest jeszcze miejsce, kopiuje wartość do $d[j]$ i~zwiększa $j$. W~przeciwnym razie zapisuje do $d[s]$ wartość, którą ta komórka już ma. Pozycje akceptowane po pierwszych $k$ pochodzą z~maski i~nie niosą danych.

*Przypadki brzegowe.* Przypadki $k = 0$ i~$n < k$ zależą tylko od długości publicznych, więc rozgałęzienie na nich nie ujawnia sekretów.

== Wariant z sortowaniem <sec:sortowanie>

W~wariancie przebiegowym adres $d[s]$ zależy od licznika $j$, a~więc od tajnego wzorca akceptacji. Wariant z~sortowaniem usuwa tę zależność: pozycje akceptowane są przenoszone na początek ciągu siecią sortującą o~stałej strukturze, tam nadpisuje się je danymi, a~następnie odwraca się sortowanie.

*Sieć bitoniczna.* Niech $N = 2^L$. Ciąg komparatorów $Cmp(N)$ buduje się następująco. Dla etapów $t = 1, dots, L$, kroków $r = 0, dots, t - 1$ i~pozycji $i = 0, dots, N - 1$ (pętle zagnieżdżone w~tej kolejności), przy $K = 2^t$ i~$J = 2^(t-1-r)$, dla każdego $i$ z~$i band J = 0$ dołącza się parę $(i, i + J)$, gdy $i band K = 0$, a~parę $(i + J, i)$ w~przeciwnym razie. Para $(a, b)$ oznacza komparator zapewniający, że klucz na pozycji $a$ nie jest większy od klucza na pozycji $b$. Jest to sieć Batchera @batcher-sorting-networks. Zależy ona wyłącznie od $N$ i~liczy
$ Cnt(N) = abs(Cmp(N)) = N / 2 dot (L (L + 1)) / 2 $
komparatorów (dla $N = 512$ jest to $11520$, dla $N = 1024$ jest to $28160$).

*Klucze i sortowanie.* Kluczem elementu $x_i$ jest bit odrzucenia $not CtLt(x_i, q)$, więc sortowanie niemalejące przenosi elementy akceptowane na początek. @alg:sort sortuje ciąg i~zapisuje transkrypt decyzji o~zamianach, a~@alg:unsort odtwarza z~niego permutację odwrotną. W~wariancie stabilnym ($theta = 1$) klucz jest rozszerzany o~pierwotny indeks elementu, więc komparatory porządkują pary leksykograficznie i~wynik sortowania jest jednoznaczny.

#figure(
  alg[
    #H[*Wejście:* $x in W^N$, $N = 2^L$, parametr publiczny $theta in {0, 1}$]
    #H[*Wyjście:* posortowany $x$, transkrypt $T in {0, 1}^(Cnt(N))$]
    #line(length: 100%, stroke: 0.4pt)
    #L(0)[$tau arrow.l (0, 1, dots, N - 1)$; $t arrow.l 0$]
    #L(0)[*dla* kolejnych par $(a, b)$ ciągu $Cmp(N)$ *wykonaj*]
    #L(1)[$r_a arrow.l not CtLt(x[a], q)$; $r_b arrow.l not CtLt(x[b], q)$ #cm[bity odrzucenia]]
    #L(1)[$g arrow.l r_a and not r_b$ #cm[klucz lewy większy od prawego]]
    #L(1)[*jeżeli* $theta = 1$ *to* $g arrow.l g or (CtEq(r_a, r_b) and CtLt(tau[b], tau[a]))$ #cm[rozstrzygnięcie remisów]]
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

*Kodowanie i dekodowanie.* Maska jest dopełniana do długości $N$ wartościami $4095 gt.eq q$ (pozycjami odrzucanymi), które po sortowaniu leżą za wszystkimi akceptowanymi i~przy powodzeniu nie otrzymują danych. Koder (@alg:encmem) sortuje, sprawdza, czy $k$-ty element jest akceptowany, nadpisuje początek danymi i~odwraca sortowanie. Dekoder (@alg:decmem) sortuje i~czyta pierwsze $k$ elementów, zerując odrzucane, aby przy $ok = 0$ zwrócony ciąg nie zawierał wartości spoza $ZZ_q$.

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

*Koszt.* Wariant wykonuje $Cnt(N)$ komparatorów, czyli $Theta(N log^2 N)$ operacji, wobec $Theta(n)$ w~wariancie przebiegowym. Transkrypt zajmuje $Cnt(N)$ bitów.

= Bezpieczeństwo w modelach PC i MEM <sec:bezpieczenstwo>

*Wariant przebiegowy (model PC).* Liczba iteracji pętli wynosi $n$, a~jedyne rozgałęzienia zależą od długości publicznych. Wszystkie decyzje zależne od danych realizują bity i~prymitywy $CtLt$, $CtEq$ i~$CtSelect$. Indeks $s$ zależy jednak od licznika $j$, a~więc od tajnego wzorca akceptacji, więc wzorzec dostępów do $d$ ujawnia informację. Wariant jest odporny w~modelu PC, ale nie na ataki przez pamięć podręczną.

*Wariant z sortowaniem (model MEM).* Rozgałęzienia zależą tylko od $k$, $n$ (a~więc $N$) i~$theta$, a~liczba iteracji wynosi $Cnt(N)$. Ciąg $Cmp(N)$ zależy tylko od $N$, więc adresy $a$ i~$b$ w~odczytach i~zapisach $x$ i~$tau$ są publiczne. Transkrypt jest czytany i~zapisywany sekwencyjnie, a~dane są kopiowane do $x[0..k)$ pod publicznymi adresami. Wartości tajne wpływają tylko na bity $g$ i~$ok$ oraz treść tablic, przetwarzane przez prymitywy stałoczasowe. Wariant jest więc odporny w~modelu MEM, a~zatem także PC.

Transkrypt $T$ jest funkcją wzorca akceptacji maski, a~więc wartością tajną: należy go wyzerować po użyciu. Dowolną sieć sortującą o~stałej strukturze, zależną tylko od $N$ i~porządkującą klucze niemalejąco, można zastosować zamiast sieci bitonicznej, a~uzasadnienia pozostają bez zmian.

= Źródła

#bibliography("bibliography.bib", style: "ieee", title: none)
