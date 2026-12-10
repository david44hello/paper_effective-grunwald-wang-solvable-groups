# Proof notes for version 1.33

## Obstruction detection and vanishing

In Remark 4.4(a,c), a cyclically trivial class restricts to zero on the cyclic Sylow subgroup. The proof checks that the elements on which a given cocycle equals a fixed coboundary form a subgroup. A witness at a Sylow generator therefore works on the whole Sylow subgroup. Its affine orbit descends to the cosets. Averaging that orbit gives a global witness because the index is invertible over a characteristic-p field. Both directions of the criterion apply to the actual quotient defining Mathlib’s first group cohomology.

For Lemma 6.1, a central group element acts on the coefficient module by a scalar different from one. Subtracting one gives an invertible scalar. For a two-cocycle, the difference between insertion of the central element in the first and second slot gives a primitive after dividing by that scalar. The paper uses degree one. The same formal argument covers degree two.

The field specialization uses joint restriction of automorphisms. Its injectivity, the product degree from linear disjointness and the finite Galois degree formula prove surjectivity. For a primitive p-th root in the cyclotomic factor lying outside the ground field, the fixed-field theorem gives an automorphism moving the root. Its power character is therefore nontrivial. Lifting this automorphism with identity first coordinate gives the central scalar on the compositum group. The statement uses the character-twisted linear dual over the prime field. Choosing a primitive root gives the customary identification of its coefficient line with the group of p-th roots of unity.

## Auxiliary conditions and tame lifting

Theorem 6.4, Step 2 first extends a functional from the image of the restriction map to the full space of linear maps using the annihilator of the kernel. Expanding in a basis of the source gives one paired evaluation per source coordinate. Expanding in a basis of the target and applying finite-dimensional double duality gives one per target coordinate. Taking the shorter expansion proves the minimum-dimension bound, including dimension zero. The arithmetic interpretation of the restriction map, the global pairing and the choice of primes by Chebotarev require separate results.

For Lemma 7.1, the discrete presentation has an inertia generator, a Frobenius generator and the tame conjugation relation. Lift a generator of the cyclic image through the given surjection. Powers of that lift give both generator images. Since the residue cardinality is one modulo the exponent, conjugation agrees with the required power. The universal property gives a homomorphism factoring through a cyclic subgroup. Identifying the profinite local Galois quotient requires additional local-field theory.

## Discriminant growth

For a layer bound with multiplier A at least two and additive term B at least zero, a shift by any C at least 2B/A absorbs the additive term. Induction on the actual number of layers gives the first numerical factor of Theorem 8.1. If the length is at most log(n)/log(2), taking logarithms of the multiplier gives the second factor with explicit constant (log(C₀)/log(2) + 3)/log(2). The caller supplies the per-layer arithmetic estimates and the series-length inequality.

## Conditional inputs

The formal statements follow Theorem 2.1 and the December 7 announcements in *ExtendedRiemannHypothesis* and the five-exponentials clause of *ClassGroupsAndFields*. The latter concerns torsion in an ideal class group. The constant is an iteration of five powers of two, starting at 2^(7(a+4)^4) times (g+1)^6, with a equal to the class-group exponent parameter times one plus the field degree. The two assumptions are separately quantified propositions and occur only in the companion.

For Proposition 2.2, the identity theorem extends a supplied entire product factorization from the half-plane of convergence. A zero of a factor is then a zero of the pole-removed zeta continuation. Hecke’s theorem and the arithmetic factorization are inputs to that application. For Theorem 2.1(2), choosing g with reciprocal 1/(g+1) at most epsilon gives a bound independent of the individual field at fixed degree and torsion parameter. Surjectivity passes the bound to finite quotients.
