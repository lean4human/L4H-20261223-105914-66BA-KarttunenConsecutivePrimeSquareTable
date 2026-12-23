# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The first ten thousand squares with at least two consecutive prime factors and no gaps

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
