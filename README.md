# The first ten thousand squares with at least two consecutive prime factors and no gaps

## Original statement

Let $B$ consist of the positive integers with at least two distinct prime factors such that every prime strictly between any two of those factors also divides the integer. Let $S$ consist of the perfect squares in $B$.

The first $10000$ members of $S$ in increasing order agree with the entire table linked from A401378. Its first $47$ entries are

$(36,144,225,324,576,900,1225,1296)$

$(2025,2304,2916,3600,5184,5625,5929,8100)$

$(9216,11025,11664,14400,18225,20449,20736,22500)$

$(26244,30625,32400,36864,44100,46656,48841,50625)$

$(57600,60025,72900,82944,90000,99225,104329,104976)$

$(129600,140625,147456,148225,164025,176400,186624)$

The declaration stores successive differences of the positive square roots, starting from zero. Read the rows in order. Each group of four characters gives one base thirty two difference, most significant digit first. The capital letters A through Z mean zero through twenty five and lowercase a through f mean twenty six through thirty one. Sum the differences through the desired position and square the result.

## Source or original work

Antti Karttunen computed the table by squaring the entries in the extended table of Leroy Quet’s A066312. The latter credits Harry J. Smith for the first thousand terms and Karttunen for the table through ten thousand.

## Definitions and assumptions

Use positive integers. There must be at least two distinct prime divisors, with no prime missing between the least and the greatest. Multiplicities are unrestricted except that a square has even exponents.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Prime divisors of the divisor sum of a square with consecutive prime factors

https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A401/A401378.seq

Paper 6b2b6e3e48baa47a9b8b3ac8 / 3 / root

SHA-256: d83e7d8795688900d1ed3f4279dd85d0733171427c21ad2eace3f44e4a0f7ddd

OEIS A401378, revision eleven, lines two to six and eighteen. Terms, definition, ten thousand row table and offset.

%S A401378 36,144,225,324,576,900,1225,1296,2025,2304,2916,3600,5184,5625,5929,
%T A401378 8100,9216,11025,11664,14400,18225,20449,20736,22500,26244,30625,
%U A401378 32400,36864,44100,46656,48841,50625,57600,60025,72900,82944,90000,99225,104329,104976,129600,140625,147456,148225,164025,176400,186624
%N A401378 Square numbers, other than prime powers, whose distinct prime factors are consecutive primes.
%H A401378 Antti Karttunen, <a href="/A401378/b401378.txt">Table of n, a(n) for n = 1..10000</a>
%H A401378 <a href="/index/Pri#prime_indices">Index entries for sequences related to prime indices in the factorization of n</a>.
%F A401378 a(n) = A066312(n)^2.
%F A401378 Conjecture: A401379(a(n)) >= 2 for all n.
%o A401378 (PARI) A401378(n) = (A066312(n)^2);
%o A401378 (PARI) is_A401378(n) = if(omega(n)<2 || !issquare(n), 0, f=factor(n); ((primepi(f[#f~,1])-primepi(f[1,1])) == (omega(n)-1)));
%o A401378 (PARI) is_A401378(k) = if(!issquare(k), 0, my(f=factor(k)); if(#f~<2, 0, forprime(p=f[1,1],f[#f~,1],if(k%p, return(0))); (1)));
%Y A401378 Terms of A066312 squared.
%Y A401378 Intersection of A000290 and A066312.
%Y A401378 Subsequences: A166329, A401377.
%Y A401378 Cf. A401379.
%K A401378 nonn
%O A401378 1,1
