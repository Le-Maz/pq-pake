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

Zadanie ukrywania struktury danych z ciała $ZZ_q$ w ciągu nieodróżnialnym od losowego ma już rozwiązanie w literaturze. Jest nim algorytm Kemeleon @irtf-cfrg-kemeleon-02, który służy temu samemu celowi, czyli osadzaniu elementów $ZZ_q$ w ciągu bitów o rozkładzie nieodróżnialnym od jednostajnego, ale działa zupełnie inaczej niż procedura opisana w tym dokumencie. Kemeleon jest obecnie opracowywany w grupie badawczej CFRG (Crypto Forum Research Group). Przedstawiona tu metoda jest alternatywnym podejściem inspirowanym próbkowaniem z odrzuceniem (ang. _rejection sampling_).

Próbkowanie z odrzuceniem (ang. _rejection sampling_) zamienia jednostajny ciąg liczb 12-bitowych, czyli elementów zbioru $W = {0, 1, dots, 2^12 - 1}$, w~jednostajny ciąg elementów $ZZ_q$, gdzie $q = 3329$ jest modułem używanym w~ML-KEM. Liczby mniejsze od $q$ są akceptowane jako elementy ciała $ZZ_q$, a~pozostałe, z~przedziału $[q, 4095]$, są odrzucane. Wynikiem są więc same liczby akceptowane, o~rozkładzie jednostajnym na~$ZZ_q$.

Ten dokument opisuje zadanie odwrotne. Dane są elementy $ZZ_q$ o~rozkładzie jednostajnym, na przykład współczynniki wielomianów w~kluczu publicznym ML-KEM, i~trzeba je osadzić w~ciągu liczb 12-bitowych, który jest nieodróżnialny od jednostajnego ciągu liczb z~$W$. Zwykłe upakowanie bitowe się tu nie nadaje, bo $q$ nie jest potęgą dwójki. Gdyby każdy element zapisać na 12 bitach, w~ciągu nigdy nie byłoby wartości $gt.eq q$, a~w~ciągu jednostajnym stanowią one ułamek $1 - q / 4096$. Taki ciąg łatwo więc odróżnić od losowego.

== Idea

Procedura korzysta z~_maski_ $m in W^n$, czyli ciągu losowych liczb 12-bitowych. Dane są wpisywane kolejno na pewnych pozycjach, które próbkowanie z~odrzuceniem zaakceptowałoby w~masce. Wszystkie pozostałe pozycje są kopiowane z~maski bez zmian. Wynik ma więc ten sam wzorzec akceptacji co maska. Dekoder odtwarza pozycje danych wyłącznie z~wzorca akceptacji wyniku.

Dokument najpierw opisuje tę koncepcję abstrakcyjnie, wraz z~przykładem i~dowodem rozkładu wyniku (sekcja~#ref(<sec:koncepcja>, supplement: none)). Następnie podaje dwa warianty realizacji, które różnią się wyborem pozycji i~sposobem ich wyznaczania:

- wariant przebiegowy (@alg:encode, @alg:decode) wpisuje dane na pierwsze $k$ pozycji akceptowanych w~masce, wykonując jeden przebieg po ciągu. Dekodowanie polega wtedy na przeczytaniu pierwszych $k$ elementów, które próbkowanie z~odrzuceniem by zaakceptowało,
- wariant z~sortowaniem (@alg:encmem, @alg:decmem) wyznacza pozycje przez sortowanie maski siecią sortującą po bicie akceptacji. Daje on stały wzorzec dostępów do pamięci kosztem większej złożoności obliczeniowej.

Rozkład wyniku zależy tylko od kilku cech wyboru pozycji, więc oba warianty mają taką samą jakość statystyczną.

Osadzenie jest możliwe tylko wtedy, gdy maska zawiera co najmniej $k$ pozycji akceptowanych. W~przeciwnym razie algorytm zwraca bit powodzenia równy $0$, a~zwrócony ciąg jest bezużyteczny. Wywołujący musi wtedy użyć nowej maski.

== Model bezpieczeństwa

Dane $d$, maska $m$ i~wynik $y$ są wartościami tajnymi. Publiczne są wyłącznie długości $n = |m|$ i~$k = |d|$ oraz parametry wariantu. Definiuje się dwa modele odporności.

- *Model licznika programu* (PC, ang. _program counter_) @pc-sec. Ciąg wykonywanych instrukcji, w~tym rozgałęzienia i~liczba iteracji pętli, nie zależy od wartości tajnych. Model ten nie wymaga, aby adresy dostępów do pamięci były niezależne od sekretów.
- *Model pamięci* (MEM). Spełniony jest warunek modelu PC oraz dodatkowo adresy wszystkich dostępów do pamięci nie zależą od wartości tajnych. Chroni to przed atakami przez pamięć podręczną.

Wariant przebiegowy jest odporny w~modelu PC, a~wariant z~sortowaniem w~modelu MEM. Konsekwencje opisano w~sekcji~#ref(<sec:bezpieczenstwo>, supplement: none).

= Koncepcja <sec:koncepcja>

Ta sekcja opisuje ideę osadzania w~sposób abstrakcyjny, bez wskazywania konkretnego algorytmu. Rozkład wyniku zależy tylko od kilku cech wyboru pozycji na dane, więc to one stanowią istotę metody. Algorytmy z~następnej sekcji są sposobami realizacji tej koncepcji.

== Oznaczenia pojęciowe

Niech $W = {0, 1, dots, 2^b - 1}$ i~$q lt.eq 2^b$. W~ML-KEM jest $b = 12$ i~$q = 3329$, a~w~przykładzie poniżej $b = 3$ i~$q = 5$. Dowody nie korzystają z~konkretnych wartości $b$ i~$q$.

Pozycję $i$ ciągu $x in W^n$ nazywa się _akceptowaną_, gdy $x_i < q$, a~w~przeciwnym razie _odrzucaną_. _Wzorcem akceptacji_ ciągu $x$ nazywa się wektor $alpha(x) in {0, 1}^n$, w~którym $alpha_i (x) = 1$ wtedy i~tylko wtedy, gdy $x_i < q$. Liczbę jedynek w~$alpha$ oznacza się $wt(alpha)$. Przez $NonRej(x)$ oznacza się podciąg elementów akceptowanych, w~kolejności występowania, czyli wyjście próbkowania z~odrzuceniem. Zachodzi $wt(alpha(x)) = abs(NonRej(x))$. Dla ustalonego $k$ niech
$ M_k = {x in W^n : wt(alpha(x)) gt.eq k}. $

Dla rozkładów prawdopodobieństwa $P$ i~$Q$ na zbiorze skończonym $X$ odległością wariacyjną (TV, ang. _total variation_) nazywa się
$ TV(P, Q) = max_(A subset.eq X) abs(P(A) - Q(A)). $

== Selekcja i schemat osadzania

#env("Definicja 1", title: [selekcja])[
  _Selekcją_ nazywa się funkcję $sigma$, która wzorcowi $alpha in {0, 1}^n$ przypisuje albo symbol $bot$, albo ciąg $(p_0, dots, p_(k-1))$ parami różnych pozycji, takich że $alpha_(p_j) = 1$ dla każdego $j$. Selekcja spełnia dwa warunki:

  - (S1) wartość $sigma(alpha)$ zależy wyłącznie od wzorca $alpha$, a~nie od wartości elementów maski,
  - (S2) $sigma(alpha) = bot$ wtedy i~tylko wtedy, gdy $wt(alpha) < k$.
]

Selekcja wskazuje, na których pozycjach akceptowanych leżą dane. Dla selekcji $sigma$ określa się schemat $"Enc"_sigma (d, m)$ i~odpowiadający mu dekoder $"Dec"_sigma (y)$.

- $"Enc"_sigma (d, m)$: niech $P = sigma(alpha(m))$. Jeśli $P = bot$, schemat zwraca $(m, 0)$. W~przeciwnym razie zwraca $(y, 1)$, gdzie $y_(p_j) = d_j$ dla $j = 0, dots, k - 1$, a~$y_i = m_i$ dla pozostałych pozycji.
- $"Dec"_sigma (y)$: niech $(p_0, dots, p_(k-1)) = sigma(alpha(y))$. Dekoder zwraca $(y_(p_0), dots, y_(p_(k-1)))$.

Wartość $y$ przy $ok = 0$ nie ma znaczenia, bo wszystkie poniższe stwierdzenia dotyczą zdarzenia $ok = 1$.

Koncepcja opiera się na czterech cechach:

+ pozycje na dane wybiera się wyłącznie na podstawie wzorca akceptacji maski (S1),
+ dane są mniejsze od $q$ i~trafiają na pozycje akceptowane w~masce, a~pozostałe pozycje są kopiowane z~maski, więc wzorzec akceptacji wyniku jest taki sam jak maski,
+ wybrane pozycje są parami różne,
+ osadzenie zawodzi dokładnie wtedy, gdy pozycji akceptowanych jest mniej niż $k$ (S2).

Pierwsza cecha pozwala dekoderowi odtworzyć pozycje danych z~samego $y$. Trzecia daje jednakową liczbę przeciwobrazów każdego wyniku, a~czwarta daje opis błędu kodowania. Sposób wyboru pozycji spośród akceptowanych jest dowolny, byleby spełniał (S1) i~(S2).

== Przykład

Niech $b = 3$, czyli $W = {0, dots, 7}$, oraz $q = 5$. Pozycje akceptowane niosą wartości $0, dots, 4$, a~odrzucane wartości $5, 6, 7$. Niech $n = 6$, $k = 3$ i~niech $sigma$ wybiera pierwsze $k$ pozycji akceptowanych ($sigma_"pref"$). Dane to $d = (3, 0, 4) in ZZ_5^3$, a~maska to $m = (6, 2, 7, 4, 1, 5)$.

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

Wzorzec $alpha(m) = (0, 1, 0, 1, 1, 0)$ ma $wt = 3 gt.eq k$, więc $sigma$ wskazuje $P = (1, 3, 4)$. Na te pozycje wpisuje się $d_0 = 3$, $d_1 = 0$, $d_2 = 4$, a~reszta jest kopiowana z~maski, co daje $y = (6, 3, 7, 0, 4, 5)$. Wzorzec wyniku to ponownie $(0, 1, 0, 1, 1, 0)$, bo każda wpisana liczba jest mniejsza od $5$. Dekoder liczy $sigma(alpha(y)) = (1, 3, 4)$ i~czyta $(y_1, y_3, y_4) = (3, 0, 4) = d$.

_Niepowodzenie._ Dla maski $m' = (6, 2, 7, 4, 5, 7)$ jest $alpha(m') = (0, 1, 0, 1, 0, 0)$ i~$wt = 2 < 3$. Schemat zwraca $ok = 0$ i~wywołujący musi wylosować nową maskę.

_Inna selekcja._ Niech $sigma_"last"$ wybiera ostatnie $k$ pozycji akceptowanych. Dla maski $m = (1, 6, 3, 2, 7, 0)$ jest $alpha(m) = (1, 0, 1, 1, 0, 1)$, więc $sigma_"last"(alpha(m)) = (2, 3, 5)$. Wynikiem jest $y = (1, 6, 3, 0, 7, 4)$. Wzorzec się nie zmienił, więc dekoder wyznacza te same pozycje i~odczytuje $(3, 0, 4)$. Kolejność pozycji akceptowanych jest tu inna niż w~$sigma_"pref"$, ale schemat działa tak samo.

_Rozkład w przykładzie._ Pozycje są akceptowane niezależnie z~prawdopodobieństwem $p = 5 / 8$, więc
$ abs(M_3) = sum_(t=3)^6 binom(6, t) 5^t 3^(6-t) = 67500 + 84375 + 56250 + 15625 = 223750, $
przy $8^6 = 262144$ wszystkich masek. Dla $y = (6, 3, 7, 0, 4, 5) in M_3$ istnieje $5^3 = 125$ par $(d, m)$ dających ten wynik: dane są wyznaczone jednoznacznie, a~maska ma dowolną wartość z~$ZZ_5$ na każdej z~pozycji $1, 3, 4$. To tyle samo dla każdego $y in M_3$. Wynik jest więc jednostajny na~$M_3$, a~odległość od jednostajnego rozkładu na~$W^6$ wynosi $1 - 223750 / 262144 = 38394 / 262144 approx 0.146$. Poniższe twierdzenie uogólnia te obserwacje.

== Dowód rozkładu wyniku

#lemma(1, title: [zachowanie wzorca])[
  Jeśli $"Enc"_sigma (d, m) = (y, 1)$, to $alpha(y) = alpha(m)$. W~konsekwencji $sigma(alpha(y)) = sigma(alpha(m))$ oraz $"Dec"_sigma (y) = d$.
]

#proof[
  Niech $P = sigma(alpha(m)) = (p_0, dots, p_(k-1))$. Poza pozycjami $p_j$ zachodzi $y_i = m_i$, więc $alpha_i (y) = alpha_i (m)$. Na pozycji $p_j$ jest $alpha_(p_j)(m) = 1$ z~definicji selekcji oraz $y_(p_j) = d_j < q$, bo $d in ZZ_q^k$, więc $alpha_(p_j)(y) = 1$. Zatem $alpha(y) = alpha(m)$.

  Z~warunku (S1) selekcja zastosowana do $alpha(y)$ daje ten sam ciąg $P$. Dekoder czyta więc $y_(p_j) = d_j$.
]

#lemma(2, title: [przeciwobraz])[
  Dla każdego $y in M_k$ istnieje dokładnie $q^k$ par $(d, m) in ZZ_q^k times W^n$ takich, że $"Enc"_sigma (d, m) = (y, 1)$. Dla $y in.not M_k$ nie istnieje żadna taka para.
]

#proof[
  Z~warunku (S2) wynika, że $"Enc"_sigma (d, m) = (dot, 1)$ wtedy i~tylko wtedy, gdy $m in M_k$. Z~lematu~1 wynika, że wtedy także $y in M_k$, bo $alpha(y) = alpha(m)$. Dla $y in.not M_k$ nie ma więc żadnej pary.

  Niech $y in M_k$ i~$P = sigma(alpha(y)) = (p_0, dots, p_(k-1))$. Ciąg $P$ istnieje na mocy (S2).

  _Każda para z przeciwobrazu ma postać opisaną poniżej._ Niech $"Enc"_sigma (d, m) = (y, 1)$. Z~lematu~1 selekcja dla $m$ daje ten sam ciąg $P$. Z~definicji schematu $d_j = y_(p_j)$ oraz $m_i = y_i$ dla $i in.not P$. Ponieważ $alpha_(p_j)(m) = 1$, wartość $m_(p_j)$ jest dowolnym elementem $ZZ_q$.

  _Każda taka para należy do przeciwobrazu._ Ponieważ $alpha_(p_j)(y) = 1$, zachodzi $y_(p_j) in ZZ_q$. Niech $d_j = y_(p_j)$, niech $m$ zgadza się z~$y$ poza pozycjami $p_j$, a~na pozycjach $p_j$ niech przyjmuje dowolne wartości z~$ZZ_q$. Wtedy $alpha(m) = alpha(y)$, więc z~(S1) selekcja dla $m$ daje $P$. Schemat wpisuje $d_j = y_(p_j)$ na pozycje $p_j$ i~kopiuje resztę maski, a~ta pokrywa się z~$y$. Wynikiem jest zatem $y$.

  Dane $d$ jest jednoznacznie wyznaczone przez $y$. Pozycje $p_j$ są parami różne, więc maskę $m$ można wybrać na $q^k$ sposobów.
]

#theorem(1, title: [rozkład wyniku])[
  Niech $d$ i~$m$ będą niezależnymi zmiennymi losowymi o~rozkładzie jednostajnym odpowiednio na $ZZ_q^k$ i~$W^n$, a~$(Y, B) = "Enc"_sigma (d, m)$ dla dowolnej selekcji $sigma$. Wtedy:

  1. $Pr[B = 1] = abs(M_k) / 2^(b n)$,
  2. przy warunku $B = 1$ zmienna $Y$ ma rozkład jednostajny na $M_k$, czyli $Pr[Y = y | B = 1] = 1 / abs(M_k)$ dla $y in M_k$,
  3. jeśli $P$ jest rozkładem $Y$ przy warunku $B = 1$, a~$Q$ rozkładem jednostajnym na $W^n$, to
    $ TV(P, Q) = 1 - abs(M_k) / 2^(b n) = sum_(t=0)^(k-1) binom(n, t) p^t (1 - p)^(n - t), quad p = q / 2^b. $
]

#proof[
  _Punkt 1._ Z~(S2) wynika, że $B = 1$ wtedy i~tylko wtedy, gdy $wt(alpha(m)) gt.eq k$, czyli $m in M_k$. Maska jest jednostajna na $W^n$, co daje podaną wartość.

  _Punkt 2._ Para $(d, m)$ ma rozkład jednostajny na zbiorze o~mocy $q^k dot 2^(b n)$. Z~lematu~2 dla każdego $y in M_k$
  $ Pr[(Y, B) = (y, 1)] = q^k / (q^k dot 2^(b n)) = 2^(-b n). $
  Prawdopodobieństwo to nie zależy od $y$. Po podzieleniu przez $Pr[B = 1]$ otrzymuje się $Pr[Y = y | B = 1] = 1 / abs(M_k)$. Jest to rozkład maski $m$ pod warunkiem $m in M_k$.

  _Punkt 3._ Dla $y in M_k$ jest $P(y) = 1 / abs(M_k) gt.eq 2^(-b n) = Q(y)$, a~dla $y in.not M_k$ jest $P(y) = 0$. Niech $delta = 1 - abs(M_k) / 2^(b n) = Q(W^n without M_k)$.

  Dla zdarzenia $A = M_k$ zachodzi $P(A) - Q(A) = 1 - abs(M_k) / 2^(b n) = delta$, więc $TV(P, Q) gt.eq delta$.

  Niech teraz $A subset.eq W^n$ będzie dowolne. Różnica $P(y) - Q(y)$ jest nieujemna na $M_k$, więc
  $ P(A) - Q(A) lt.eq sum_(y in A inter M_k) (P(y) - Q(y)) lt.eq sum_(y in M_k) (P(y) - Q(y)) = delta. $
  Różnica $Q(y) - P(y)$ jest niedodatnia na $M_k$, więc
  $ Q(A) - P(A) lt.eq sum_(y in A without M_k) Q(y) lt.eq Q(W^n without M_k) = delta. $
  Zatem $abs(P(A) - Q(A)) lt.eq delta$ dla każdego $A$, czyli $TV(P, Q) = delta$.

  _Postać sumy._ W~jednostajnej masce każda pozycja jest akceptowana niezależnie z~prawdopodobieństwem $p = q / 2^b$. Liczba pozycji akceptowanych ma więc rozkład dwumianowy $Bin(n, p)$, a~$delta$ jest prawdopodobieństwem, że jest ich mniej niż $k$.
]

Kolejność i~wybór konkretnych pozycji akceptowanych wpływają tylko na to, jak dekoder odczytuje dane, a~nie na rozkład wyniku. Gdyby $sigma$ zależała od wartości elementów maski, a~nie tylko od wzorca, lemat~1 przestałby zachodzić, jak pokazuje przykład powyżej.

*Wniosek praktyczny.* Parametry $n$ i~$k$ należy dobrać tak, aby $TV(P, Q)$ było pomijalne. Można też pozwolić wywołującemu losować nową maskę po każdym niepowodzeniu. Wtedy wynik ma dokładnie rozkład jednostajny na $M_k$, czyli rozkład jednostajnej maski pod warunkiem $m in M_k$.

= Algorytmy realizujące koncept

== Oznaczenia i prymitywy

Ciągi i~tablice są traktowane tak samo. Są one indeksowane od zera, $|x|$ oznacza długość $x$, a~$epsilon$ oznacza ciąg pusty. Przez $Zeros(n)$ oznacza się ciąg złożony z~$n$ zer, na przykład $Zeros(3) = (0, 0, 0)$.

Pojęcia pozycji akceptowanej i~odrzucanej, wzorca akceptacji $alpha$, liczby $wt$ oraz podciągu $NonRej$ zdefiniowano w~sekcji~#ref(<sec:koncepcja>, supplement: none) (dla algorytmów $b = 12$, czyli $W = {0, 1, dots, 4095}$). Dla $i in {0, dots, n}$ niech
$ c_i (x) = abs(NonRej(x[0..i))) $
będzie liczbą pozycji akceptowanych wśród pierwszych $i$ elementów $x$, gdzie $x[0..i)$ oznacza $x_0, dots, x_(i-1)$. Wtedy $c_0 (x) = 0$, a~$c_n (x) = abs(NonRej(x))$.

Bity $b in {0, 1}$ służą jako maski decyzji, a~wykonuje się na nich operacje $and$, $or$ i~$not$. Zakłada się, że poniższe prymitywy działają w~stałym czasie, bez rozgałęzień zależnych od argumentów i~z~adresami dostępów niezależnymi od argumentów:

- $CtLt(a, b)$ zwraca $1$, gdy $a < b$, a~w~przeciwnym razie $0$,
- $CtEq(a, b)$ zwraca $1$, gdy $a = b$, a~w~przeciwnym razie $0$,
- $CtSelect(c, x, y)$ zwraca $x$, gdy $c = 1$, a~w~przeciwnym razie $y$,
- $CtSwap(c, x, y)$ zamienia wartości zmiennych $x$ i~$y$, gdy $c = 1$, a~w~przeciwnym razie ich nie zmienia. Obie zmienne są zawsze odczytywane i~zapisywane.

== Specyfikacja

Algorytmy $EncodePcSec$ i~$EncodeMemSec_theta$ przyjmują dane $d in ZZ_q^k$ oraz maskę $m in W^n$. Zwracają parę $(y, ok)$, gdzie $y in W^n$, a~$ok in {0, 1}$ jest bitem powodzenia. Algorytmy $DecodePcSec$ i~$DecodeMemSec_theta$ przyjmują ciąg $y in W^n$ oraz długość danych $k$. Zwracają parę $(d, ok)$, gdzie $d in ZZ_q^k$. Gdy $ok = 0$, zwrócony ciąg jest zawartością częściową i~musi zostać odrzucony.

Parametr publiczny $theta in {0, 1}$ wybiera wariant sieci sortującej (niestabilny dla $theta = 0$, stabilny dla $theta = 1$). Dekoder musi używać tej samej wartości $theta$ co koder.

== Algorytmy wariantu przebiegowego

@alg:encode osadza dane w~masce, a~@alg:decode je odczytuje. Oba przetwarzają ciąg jednym przebiegiem. Zmienna $j$ jest licznikiem elementów danych, które już osadzono albo odczytano.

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

== Opis działania wariantu przebiegowego

*Osadzanie.* W~algorytmie $EncodePcSec$ zmienna $h$ wskazuje, czy zostały jeszcze dane do osadzenia, a~zmienna $u$ wskazuje, czy bieżąca pozycja ma zostać nadpisana daną. Tak się dzieje tylko wtedy, gdy pozycja jest akceptowana w~masce ($m[i] < q$) i~dane jeszcze się nie skończyły. W~przeciwnym razie na pozycji zostaje wartość maski. Gdy dane się skończą, $h = 0$, a~odczyt $d[s]$ dotyczy ostatniego elementu tablicy. Odczytana wartość jest wtedy ignorowana, bo $u = 0$. Dzięki takiemu doborowi indeksu $s$ odczyt nigdy nie wychodzi poza tablicę i~nie wymaga rozgałęzienia. Bit $ok$ ma wartość $1$ dokładnie wtedy, gdy osadzono wszystkie $k$ elementów danych.

*Odczyt.* Algorytm $DecodePcSec$ działa symetrycznie. Dla każdej pozycji sprawdza, czy zostałaby ona zaakceptowana. Jeśli tak i~w~$d$ jest jeszcze miejsce, kopiuje wartość do $d[j]$ i~zwiększa $j$. W~przeciwnym razie zapisuje do $d[s]$ wartość, którą ta komórka już ma, więc tablica się nie zmienia. Pozycje akceptowane po pierwszych $k$ są pomijane, bo pochodzą z~maski i~nie niosą danych.

*Przypadki brzegowe.* Przypadki $k = 0$ i~$n < k$ zależą tylko od długości, które są publiczne, więc rozgałęzienie na nich nie ujawnia informacji tajnych. Gdy $n < k$, osadzenie nie może się udać, bo maska ma za mało pozycji. W~algorytmie $EncodePcSec$ wynika to wprost z~przebiegu pętli, więc nie trzeba tego przypadku obsługiwać osobno.

== Wariant z sortowaniem <sec:sortowanie>

Wariant przebiegowy wyznacza pozycję danej za pomocą licznika $j$, który zależy od tajnego wzorca akceptacji. Adres dostępu $d[s]$ ujawnia więc informację o~wartościach tajnych. Wariant z~sortowaniem usuwa tę zależność. Pozycje akceptowane są przenoszone na początek ciągu siecią sortującą o~stałej strukturze, w~tym miejscu nadpisuje się je danymi, a~następnie odwraca się sortowanie.

*Sieć bitoniczna.* Niech $N = 2^L$. Ciąg komparatorów $Cmp(N)$ jest ciągiem par pozycji $(a, b)$ budowanym następująco. Dla etapów $t = 1, dots, L$, kroków $r = 0, dots, t - 1$ i~pozycji $i = 0, dots, N - 1$ (pętle zagnieżdżone w~tej kolejności), przy $K = 2^t$ i~$J = 2^(t-1-r)$, dla każdego $i$ spełniającego $i band J = 0$ dołącza się parę $(i, i + J)$, gdy $i band K = 0$, a~parę $(i + J, i)$ w~przeciwnym razie. Para $(a, b)$ oznacza komparator, który zapewnia, że klucz na pozycji $a$ nie jest większy od klucza na pozycji $b$. Każda warstwa $(t, r)$ zawiera $N / 2$ komparatorów, więc
$ Cnt(N) = abs(Cmp(N)) = N / 2 dot (L (L + 1)) / 2. $
Ciąg $Cmp(N)$ zależy wyłącznie od $N$. Jest to bitoniczna sieć sortująca Batchera @batcher-sorting-networks, która porządkuje niemalejąco dowolny ciąg kluczy.

*Klucze.* Kluczem elementu $x_i$ jest bit odrzucenia $r_i = not CtLt(x_i, q)$, czyli $r_i = 1$ dla pozycji odrzucanych. Sortowanie niemalejące po kluczu przenosi więc elementy akceptowane na początek.

*Sortowanie i odwracanie.* @alg:sort sortuje ciąg i~zapisuje transkrypt decyzji o~zamianach, a~@alg:unsort odtwarza z~niego permutację odwrotną. W~wariancie stabilnym ($theta = 1$) klucz jest rozszerzany o~pierwotny indeks elementu, który przechowuje tablica $tau$. Komparatory porządkują wtedy pary $(r, "indeks")$ leksykograficznie, co przy parami różnych kluczach daje jednoznaczny wynik sortowania.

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

*Kodowanie i dekodowanie.* Maska jest dopełniana do długości $N$ wartościami $4095 gt.eq q$, czyli pozycjami odrzucanymi. Dopełnienie nigdy nie otrzymuje danych w~przypadku powodzenia, bo po sortowaniu leży za wszystkimi pozycjami akceptowanymi.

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

Gdy $ok = 1$, początek posortowanej tablicy składa się wyłącznie z~elementów akceptowanych i~$CtSelect$ w~dekoderze zwraca je bez zmian. Gdy $ok = 0$, zerowanie elementów odrzucanych sprawia, że zwrócony ciąg nie zawiera wartości spoza $ZZ_q$. Zawartość ta i~tak jest bezużyteczna.

*Koszt.* Wariant z~sortowaniem wykonuje $Cnt(N)$ komparatorów, czyli $Theta(N log^2 N)$ operacji, wobec $Theta(n)$ w~wariancie przebiegowym. Dla $N = 512$ jest to $11520$ komparatorów, a~dla $N = 1024$ jest ich $28160$. Transkrypt zajmuje $Cnt(N)$ bitów decyzji.

= Własności

== Poprawność wariantu przebiegowego

#lemma(3, title: [licznik])[
  Niech $k gt.eq 1$. Niech $x = m$ w~algorytmie $EncodePcSec$ i~$x = y$ w~algorytmie $DecodePcSec$. Przez $j_i$ oznacza się wartość zmiennej $j$ przed iteracją o~numerze $i$ (a~$j_n$ po ostatniej iteracji). Przez $beta_i$ oznacza się bit $u$ w~algorytmie $EncodePcSec$ i~bit $w$ w~algorytmie $DecodePcSec$, wyznaczony w~iteracji $i$. Wtedy dla każdego $i in {0, dots, n}$:

  1. $j_i = min(k, c_i (x))$,

  a~dla każdego $i in {0, dots, n - 1}$:

  2. $s in {0, dots, k - 1}$,
  3. $beta_i = 1$ wtedy i~tylko wtedy, gdy $x_i < q$ i~$c_i (x) < k$,
  4. jeśli $beta_i = 1$, to $s = c_i (x)$.
]

#proof[
  Punkt~1 wynika z~indukcji po $i$. Dla $i = 0$ zachodzi $j_0 = 0 = min(k, c_0 (x))$. Przy założeniu, że $j_i = min(k, c_i (x))$ dla pewnego $i < n$, zachodzi $j_i lt.eq k$, więc $h = not CtEq(k, j_i) = 1$ wtedy i~tylko wtedy, gdy $j_i < k$, czyli gdy $c_i (x) < k$.

  Jeśli $h = 1$, to $s = j_i = c_i (x) lt.eq k - 1$. Jeśli $h = 0$, to $s = k - 1$. W~obu przypadkach zachodzi więc punkt~2, a~przy $h = 1$ jest $s = c_i (x)$. Bit $beta_i$ jest koniunkcją $CtLt(x_i, q)$ i~$h$, co daje punkt~3. Jeśli $beta_i = 1$, to $h = 1$, więc $s = c_i (x)$, co daje punkt~4.

  Pozostaje wyznaczyć $j_(i+1) = j_i + beta_i$ w~trzech przypadkach:

  - Jeśli $beta_i = 1$, to $c_i (x) < k$ oraz $c_(i+1)(x) = c_i (x) + 1 lt.eq k$. Zatem $j_(i+1) = c_i (x) + 1 = min(k, c_(i+1)(x))$.
  - Jeśli $beta_i = 0$ i~$x_i gt.eq q$, to $c_(i+1)(x) = c_i (x)$ oraz $j_(i+1) = j_i$, więc teza wynika z~założenia indukcyjnego.
  - Jeśli $beta_i = 0$ i~$x_i < q$, to z~punktu~3 wynika $c_i (x) gt.eq k$, a~więc również $c_(i+1)(x) = c_i (x) + 1 gt.eq k$. Zatem $j_(i+1) = j_i = k = min(k, c_(i+1)(x))$.
]

#theorem(2, title: [poprawność])[
  Niech $d in ZZ_q^k$, $m in W^n$ i~$(y, ok) = EncodePcSec(d, m)$. Wówczas:

  1. $ok = 1$ wtedy i~tylko wtedy, gdy $abs(NonRej(m)) gt.eq k$.

  Niech teraz $ok = 1$ i~niech $p_0 < dots < p_(k-1)$ będą pierwszymi $k$ pozycjami akceptowanymi w~$m$. Wtedy:

  2. $y_(p_j) = d_j$ dla $j = 0, dots, k - 1$, a~$y_i = m_i$ dla wszystkich pozostałych pozycji $i$,
  3. $y$ ma ten sam wzorzec akceptacji co $m$. W~szczególności $p_0, dots, p_(k-1)$ są pierwszymi $k$ pozycjami akceptowanymi w~$y$,
  4. $DecodePcSec(y, k) = (d, 1)$.
]

#proof[
  Jeśli $k = 0$, to algorytm $EncodePcSec$ zwraca $(m, 1)$. Punkt~1 zachodzi, bo $abs(NonRej(m)) gt.eq 0$. Punkty~2 i~3 są spełnione, bo zbiór pozycji $p_j$ jest pusty i~$y = m$. W~punkcie~4 algorytm $DecodePcSec$ zwraca $(epsilon, 1)$, a~$d = epsilon$. Dalej niech $k gt.eq 1$.

  _Punkt 1._ Z~lematu~3 (punkt~1) dla $x = m$ po pętli jest $j_n = min(k, c_n (m))$. Wartość $ok = CtEq(j_n, k)$ jest równa $1$ wtedy i~tylko wtedy, gdy $min(k, c_n (m)) = k$, czyli gdy $c_n (m) = abs(NonRej(m)) gt.eq k$.

  _Punkt 2._ Z~punktu~1 wynika $c_n (m) gt.eq k$, więc pozycje $p_0, dots, p_(k-1)$ istnieją i~$c_(p_j)(m) = j$. Niech $i = p_j$. Wtedy $m_i < q$ oraz $c_i (m) = j < k$, więc z~lematu~3 (punkty~3 i~4) $u = 1$ i~$s = j$. Algorytm wykonuje $y[i] arrow.l CtSelect(1, d[j], m[i])$, czyli $y_(p_j) = d_j$.

  Niech teraz $i$ będzie pozycją spoza ${p_0, dots, p_(k-1)}$. Jeśli $m_i gt.eq q$, to z~lematu~3 (punkt~3) $u = 0$. Jeśli $m_i < q$, to $i$ jest $l$-tą pozycją akceptowaną dla pewnego $l gt.eq k$, czyli $c_i (m) gt.eq k$, więc również $u = 0$. W~obu przypadkach $y_i = CtSelect(0, d[s], m[i]) = m_i$.

  _Punkt 3._ Dla $i = p_j$ zachodzi $m_i < q$ oraz $y_i = d_j < q$, bo $d in ZZ_q^k$. Dla pozostałych pozycji $y_i = m_i$ na mocy punktu~2. Wzorce akceptacji $m$ i~$y$ są więc równe, skąd $c_i (y) = c_i (m)$ dla każdego $i$ i~pierwszymi $k$ pozycjami akceptowanymi w~$y$ są $p_0, dots, p_(k-1)$.

  _Punkt 4._ Z~punktu~1 wynika $n gt.eq c_n (m) gt.eq k$, więc algorytm $DecodePcSec$ nie kończy się na sprawdzeniu $n < k$. Lemat~3 stosuje się dla $x = y$. Z~punktu~3 wynika $c_i (y) = c_i (m)$, więc bit $w$ jest równy $1$ dokładnie na pozycjach $p_0, dots, p_(k-1)$, a~na pozycji $p_j$ jest $s = c_(p_j)(y) = j$. Niech $d'$ oznacza tablicę wynikową dekodera. Na pozycji $p_j$ algorytm wykonuje $d'[j] arrow.l y_(p_j) = d_j$. W~pozostałych iteracjach $w = 0$, więc przypisanie $d'[s] arrow.l CtSelect(0, y[i], d'[s])$ nie zmienia tablicy. Każda komórka $d'[0], dots, d'[k-1]$ jest zatem zapisana dokładnie raz wartością $d_j$, czyli $d' = d$. Z~lematu~3 wynika też $j_n = min(k, c_n (y)) = min(k, c_n (m)) = k$, więc $ok = 1$.
]

== Rozkład wyniku algorytmów <sec:rozklad>

Algorytm $EncodePcSec$ jest schematem $"Enc"_(sigma_"pref")$, gdzie $sigma_"pref" (alpha)$ to pozycje pierwszych $k$ jedynek w~$alpha$ w~kolejności rosnącej, a~$bot$ przy $wt(alpha) < k$. Wynika to wprost z~punktów~1 i~2 twierdzenia~2. Dekoder $DecodePcSec$ jest odpowiednikiem $"Dec"_(sigma_"pref")$ na mocy punktu~4 tego twierdzenia. Algorytmy $EncodeMemSec_theta$ są schematami $"Enc"_(sigma_"sort"^theta)$ (sekcja~#ref(<sec:sortowanie-dowod>, supplement: none)). Twierdzenie~1 daje więc dla wszystkich trzech algorytmów jednostajność wyniku na $M_k$ i~tę samą wartość $TV(P, Q)$, przy $b = 12$ i~$2^b = 4096$.

== Wariant z sortowaniem jako schemat selekcji <sec:sortowanie-dowod>

Aby zastosować twierdzenie~1 do algorytmów $EncodeMemSec_theta$ i~$DecodeMemSec_theta$, wystarczy wskazać selekcję, którą te algorytmy realizują, i~sprawdzić warunki (S1) i~(S2). Niech $N = 2^L gt.eq n$. Wzorzec akceptacji ciągu $x in W^N$ definiuje się tak samo jak dla $W^n$.

#lemma(4, title: [własności sortowania])[
  Niech $theta in {0, 1}$, $x in W^N$ i~$alpha = alpha(x)$. Wtedy $Sort_theta (x)$ zwraca ciąg $z$ oraz transkrypt $T$, dla których istnieje permutacja $pi$ zbioru ${0, dots, N - 1}$ taka, że $z_j = x_(pi(j))$ dla każdego $j$. Przy tym:

  1. $T$ i~$pi$ zależą wyłącznie od $alpha$ i~$theta$, a~nie od wartości elementów $x$,
  2. $alpha_(pi(j)) = 1$ dla $j < wt(alpha)$ oraz $alpha_(pi(j)) = 0$ dla $j gt.eq wt(alpha)$,
  3. dla $theta = 1$ zachodzi $pi(0) < pi(1) < dots < pi(wt(alpha) - 1)$, czyli pierwsze $wt(alpha)$ pozycji $pi$ to pozycje akceptowane w~kolejności rosnącej.

  Ponadto $Unsort(w, T)$ zwraca ciąg $v$ taki, że $v_(pi(j)) = w_j$ dla każdego ciągu $w in W^N$.
]

#proof[
  Elementowi startującemu na pozycji $i$ przypisuje się klucz $kappa_i = r_i$ dla $theta = 0$ oraz $kappa_i = (r_i, i)$ porównywany leksykograficznie dla $theta = 1$, gdzie $r_i = 1 - alpha_i (x)$. Zmienna $tau$ w~@alg:sort przechowuje pierwotne indeksy elementów aktualnie leżących na kolejnych pozycjach, więc w~każdym komparatorze $(a, b)$ bit $g$ jest równy $1$ dokładnie wtedy, gdy klucz elementu na pozycji $a$ jest ściśle większy od klucza elementu na pozycji $b$. Dla $theta = 0$ jest to warunek $r_a > r_b$, a~dla $theta = 1$ warunek $r_a > r_b$ lub ($r_a = r_b$ i~$tau_a > tau_b$). Algorytm jest więc siecią komparatorów $Cmp(N)$ wykonującą zamiany na podstawie kluczy.

  _Punkt 1._ Ciąg komparatorów $Cmp(N)$ zależy tylko od $N$. Przez indukcję po numerze komparatora stan sieci (położenie każdego elementu) wyznaczają klucze $kappa_i$ i~wcześniejsze decyzje, a~każda decyzja $g$ jest funkcją kluczy elementów na pozycjach $a$ i~$b$. Klucze $kappa_i$ zależą tylko od $alpha$ (i~od indeksu $i$ dla $theta = 1$). Zatem $T$ oraz złożenie zamian $pi$ zależą tylko od $alpha$ i~$theta$.

  _Punkty 2 i 3._ Sieć bitoniczna sortuje niemalejąco każdy ciąg kluczy @batcher-sorting-networks. Po jej wykonaniu klucze są więc uporządkowane niemalejąco względem pozycji. Dla $theta = 0$ oznacza to, że najpierw leżą wszystkie elementy o~$r = 0$, czyli akceptowane, w~liczbie $wt(alpha)$. Dla $theta = 1$ klucze są parami różne, więc kolejność jest wyznaczona jednoznacznie: najpierw elementy akceptowane w~kolejności rosnących indeksów, potem odrzucane w~kolejności rosnących indeksów. To daje punkty~2 i~3.

  _Odwracanie._ Każda zamiana wykonana przez $CtSwap$ jest inwolucją. Odtworzenie zamian z~transkryptu w~odwrotnej kolejności daje permutację odwrotną do $pi$, czyli $v_(pi(j)) = w_j$.
]

#theorem(3, title: [poprawność i rozkład wariantu z sortowaniem])[
  Niech $theta in {0, 1}$, $d in ZZ_q^k$, $m in W^n$ i~$(y, ok) = EncodeMemSec_theta (d, m)$. Wówczas:

  1. $ok = 1$ wtedy i~tylko wtedy, gdy $abs(NonRej(m)) gt.eq k$,
  2. jeśli $ok = 1$, to $alpha(y) = alpha(m)$ oraz $DecodeMemSec_theta (y, k) = (d, 1)$,
  3. dla $theta = 1$ i~$ok = 1$ wynik jest równy $EncodePcSec(d, m)$, a~$DecodeMemSec_1$ zwraca to samo co $DecodePcSec$,
  4. jeśli $d$ i~$m$ są niezależne i~jednostajne, to dla $(Y, B) = (y, ok)$ zachodzą punkty~1 do~3 twierdzenia~1. W~szczególności $TV(P, Q)$ jest takie samo jak dla $EncodePcSec$ i~nie zależy od $theta$.
]

#proof[
  Jeśli $k = 0$, to algorytm zwraca $(m, 1)$ i~punkty~1 do~3 zachodzą tak samo jak w~dowodzie twierdzenia~2. Niech dalej $k gt.eq 1$. Jeśli $n < k$, to $abs(NonRej(m)) lt.eq n < k$ i~algorytm zwraca $ok = 0$, co jest zgodne z~punktem~1. Dalej niech $n gt.eq k$.

  _Selekcja._ Dla $alpha in {0, 1}^n$ niech $alpha' = (alpha, 0, dots, 0) in {0, 1}^N$ i~niech $pi$ będzie permutacją z~lematu~4 dla $alpha'$ i~$theta$. Definiuje się $sigma_"sort"^theta (alpha) = bot$ dla $wt(alpha) < k$ oraz $sigma_"sort"^theta (alpha) = (pi(0), dots, pi(k - 1))$ w~przeciwnym razie. Pozycje te są parami różne, bo $pi$ jest permutacją. Dla $j < k lt.eq wt(alpha') = wt(alpha)$ z~lematu~4 (punkt~2) pozycja $pi(j)$ jest akceptowana w~$alpha'$, a~dopełnienie jest odrzucane, więc $pi(j) < n$ i~$alpha_(pi(j)) = 1$. Warunek (S1) wynika z~lematu~4 (punkt~1), a~(S2) z~definicji. Jest to więc selekcja. Dla $theta = 1$ z~lematu~4 (punkt~3) jest $sigma_"sort"^1 = sigma_"pref"$.

  _Punkt 1._ Niech $z$ będzie wynikiem sortowania dopełnionej maski. Z~lematu~4 wynika $z_j = x_(pi(j))$, więc $ok = CtLt(z_(k-1), q) = 1$ wtedy i~tylko wtedy, gdy $alpha'_(pi(k-1)) = 1$. Z~lematu~4 (punkt~2) zachodzi to dokładnie wtedy, gdy $k - 1 < wt(alpha')$, czyli gdy $abs(NonRej(m)) gt.eq k$.

  _Zgodność ze schematem._ Niech $ok = 1$. Po nadpisaniu początku mamy $z'_j = d_j$ dla $j < k$ i~$z'_j = x_(pi(j))$ dla $j gt.eq k$. Z~lematu~4 (część o~odwracaniu) wynik odwracania $v$ spełnia $v_(pi(j)) = z'_j$. Zatem $v_(pi(j)) = d_j$ dla $j < k$, a~na pozostałych pozycjach $v_i = x_i$. Po obcięciu do $n$ pozycji jest to dokładnie wynik $"Enc"_(sigma_"sort"^theta)(d, m)$, bo pozycje $pi(j)$ dla $j < k$ leżą w~$[0, n)$.

  _Punkt 2._ Równość wzorców i~$"Dec"_sigma (y) = d$ wynikają z~lematu~1. Dekoder $DecodeMemSec_theta$ sortuje dopełniony ciąg $y$. Ponieważ $alpha(y) = alpha(m)$, wzorzec dopełnionego $y$ jest równy $alpha'$, więc z~lematu~4 (punkt~1) permutacja jest ta sama $pi$ i~$z_j = y_(pi(j)) = d_j$ dla $j < k$. Są to elementy akceptowane, więc $CtSelect$ zwraca je bez zmian, a~$ok = CtLt(z_(k-1), q) = 1$.

  _Punkt 3._ Dla $theta = 1$ selekcja $sigma_"sort"^1$ jest równa $sigma_"pref"$, a~$EncodePcSec$ jest schematem $"Enc"_(sigma_"pref")$. Oba algorytmy dają więc ten sam wynik przy $ok = 1$. To samo dotyczy dekoderów.

  _Punkt 4._ Algorytm $EncodeMemSec_theta$ jest schematem $"Enc"_(sigma_"sort"^theta)$ w~zdarzeniu $ok = 1$, a~dla $ok = 0$ różni się od niego tylko wynikiem częściowym, który nie ma znaczenia w~twierdzeniu~1. Teza wynika więc z~tego twierdzenia.
]

Z~punktu~3 wynika, że wariant stabilny i~wariant przebiegowy są wzajemnie zamienialne: dekoder jednego z~nich odczytuje wynik drugiego. Wariant niestabilny ($theta = 0$) umieszcza dane w~tych samych zbiorach pozycji akceptowanych, ale w~innej kolejności, która zależy od kolejności zamian w~sieci. Kodera i~dekodera o~różnych wartościach $theta$ nie wolno więc łączyć. Zaletą wariantu niestabilnego jest brak tablicy $tau$ i~związanych z~nią dodatkowych operacji.

== Bezpieczeństwo w modelach PC i MEM <sec:bezpieczenstwo>

*Wariant przebiegowy (model PC).*
- Liczba iteracji pętli wynosi $n$, a~jedyne rozgałęzienia ($k = 0$ i~$n < k$) zależą od długości publicznych.
- Wszystkie decyzje zależne od danych są realizowane przez bity i~prymitywy $CtLt$, $CtEq$ i~$CtSelect$. W~szczególności osadzanie i~odczyt używają $CtSelect$ zamiast instrukcji warunkowych.
- Indeks $s$ zależy od licznika $j$, a~ten od tajnego wzorca akceptacji maski. Wzorzec dostępów do tablicy $d$ ujawnia więc informację o~wartościach tajnych. Wariant przebiegowy jest odporny w~modelu PC, ale nie na ataki przez pamięć podręczną.

*Wariant z sortowaniem (model MEM).*
- Rozgałęzienia zależą tylko od wartości publicznych: $k$, $n$ (a~więc także $N$) i~$theta$. Liczba iteracji pętli w~@alg:sort i~@alg:unsort wynosi $Cnt(N)$.
- Ciąg $Cmp(N)$ zależy wyłącznie od $N$, więc adresy $a$ i~$b$ używane w~odczytach i~zapisach tablic $x$ i~$tau$ są publiczne. Transkrypt $T$ jest czytany i~zapisywany sekwencyjnie. Dane są kopiowane do $x[0..k)$ pod publicznymi adresami, a~dekoder czyta $x[k - 1]$ oraz $x[j]$ dla $j = 0, dots, k - 1$.
- Wartości tajne wpływają wyłącznie na bity $g$ i~$ok$ oraz na treść tablic, przetwarzane przez $CtLt$, $CtEq$, $CtSelect$ i~$CtSwap$. Prymityw $CtSwap$ zawsze odczytuje i~zapisuje obie zmienne.
- Transkrypt $T$ jest funkcją wzorca akceptacji maski, a~więc wartością tajną. Należy go traktować jak inne sekrety, w~tym wyzerować po użyciu.
- Wariant jest odporny w~modelu MEM, a~więc także w~modelu PC, kosztem złożoności $Theta(N log^2 N)$.

Dowolną sieć sortującą o~stałej strukturze można zastosować zamiast sieci bitonicznej, o~ile zależy od niej tylko $N$, a~jej komparatory porządkują klucze zgodnie z~lematem~4. Sieci o~mniejszej liczbie komparatorów obniżają koszt, a~dowody z~tej sekcji pozostają bez zmian.

= Źródła

#bibliography("bibliography.bib", style: "ieee", title: none)
