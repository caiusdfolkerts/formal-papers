# The bigraded Frobenius series of a Garsia–Haiman module

[`FrobeniusPillar.lean`](FrobeniusPillar.lean) proves Haiman's Frobenius formula with the
Haglund–Haiman–Loehr filling sum on the right. The variable of row degree is $t$ and
that of column degree is $q$. The module docstring outlines the comparison of characters.
The [supporting modules](../SymmetricGroup/GarsiaHaiman) develop the two column tests,
the model on the regular representation and the signed filling argument.

## Source & Attribution

The statement combines [Haiman (2001), §3.9, (57) and Theorem 3.2](https://doi.org/10.1090/S0894-0347-01-00373-3)
and [Haglund, Haiman and Loehr (2005), Theorem 2.2](https://doi.org/10.1090/S0894-0347-05-00485-6).
The original PaperLib development also refers to
[Sam Armon, *A proof of the $n!/2$ conjecture for hook shapes*](https://arxiv.org/abs/2203.15146v2)
([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)).

The regular representation argument adapts Stephen Griffeth,
[*The $n!$ theorem via quaternionic rotation of Cherednik algebras*](https://arxiv.org/abs/2611.27113v2),
§§2–4 ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)).
Here one balances the orbit of a real grid. Compactness gives a balanced tuple at spacing
zero. A Koszul complex and a triangular lift of Jucys–Murphy operators then recover the
bigraded character.

Several proofs build on the following Lean formalizations by Caius Folkerts
(Copyright 2026 Caius Folkerts, Apache License, Version 2.0). The linked papers by
the same author are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

* [Higher Specht bases for Springer and Δ-Springer rings](https://doi.org/10.5281/zenodo.24168184)
  and its [Lean proofs](https://github.com/caiusdfolkerts/research/tree/4b455f80df437627864bbf3b44ccd44e03a92de8/higher_specht_bases/source)
  supply the alternant, contraction and triangular pairing arguments in
  [`Alternant`](../../Algebra/MvPolynomial/Alternant.lean), `Apolar` and `CharacterUniqueness`.
  Each label now carries both coordinates of a cell. The coefficient test identifies
  the alternating functional up to scale. The triangular pairing detects the least
  content in a signed row expansion, even when several shapes have that content.
* [Monomial bases for two-fermion coinvariants](https://doi.org/10.5281/zenodo.24168002)
  and its [Lean proofs](https://github.com/caiusdfolkerts/research/tree/4b455f80df437627864bbf3b44ccd44e03a92de8/two_fermion_coinvariants/source)
  supply the creation and contraction calculus in `Exterior`. The commutator with an
  occupation operator gives the action of a transposition. Grouping by equal contents
  in [`Content`](../../Combinatorics/Young/Content.lean) parallels the grouping of weights
  in the same paper. The separation step uses TauCeti's Vandermonde criterion.
* [The Hivert–Thiéry conjecture and differential normal forms](https://doi.org/10.5281/zenodo.24167807)
  and its [Lean proofs](https://github.com/caiusdfolkerts/research/tree/4b455f80df437627864bbf3b44ccd44e03a92de8/deformed_coinvariants/source)
  provide the homogeneous projection and graded quotient arguments in `GradedTrace`.
  The symmetric and skew-symmetric sum calculation gives the square-zero relation
  in `KoszulTrace`.
