# Continuous selections for sets of n points: every prime is needed

## 1. Statements

All spaces are Hausdorff. For a space X and n ≥ 1 let **[X]ⁿ** be the family of all subsets of X with
exactly n points, and let **F_n(X)** be the family of all nonempty subsets of X with at most n points,
with the Vietoris topology. A *continuous selection* for a family 𝒟 of sets is a continuous map g : 𝒟 → X
with g(S) ∈ S for every S ∈ 𝒟. We refer to V. Gutev, *Extension of hyperspace selections*,
arXiv:2310.19085v2, as [G]. A theorem of J. A. Cruz Chapital (2022), Theorem 6.14 of [G], says: if [X]^p
has a continuous selection for every prime p, then F_n(X) has a continuous selection for every n ≥ 2.

**Theorem.** Let P be a nonempty set of prime numbers. There is a zero-dimensional scattered Hausdorff
space X such that for every n ≥ 1

* (a) [X]ⁿ has a continuous selection if and only if n is not a sum of elements of P (the summands may be
  equal, and one summand is allowed);
* (b) F_n(X) has a continuous selection if and only if n < min P.

**Corollary.**

* No prime can be left out in the theorem of Cruz Chapital: for every prime p there is a space X such that
  [X]^q has a continuous selection for every prime q ≠ p, but [X]^p has none.
* Question 47 of [G]: there is a space X with continuous selections for F₂(X) and for [X]⁴, but with none
  for F₄(X).
* Question 49 of [G]: there is a zero-dimensional scattered space X with a continuous weak selection (this
  means: a continuous selection for F₂(X)) such that [X]³ has no continuous selection.
* Question 53 of [G]: there is a space X such that F₃(X) \ F₂(X) has a continuous selection, but [X]^k has
  none for any k > 3.
* Question 54 of [G]: for every n ≥ 2 there is a space X such that F_n(X) has a continuous selection, but
  F_k(X) has none for some k > n.

*Proof of the corollary.* For the first part take P = {p}; a prime q ≠ p is not a multiple of p. For
Questions 47 and 49 take P = {3}; note that 4 is not a multiple of 3. For Question 53 take P = {2, 5}:
here 3 is not a sum of elements of P, every k ≥ 4 is one (k = 2a, or k = 5 + 2a), and F₃(X) \ F₂(X) =
[X]³. For Question 54 take P = {p} with a prime p > n, and k = p. ∎

## 2. The space

The points of X come in *blocks* (p, k) with p ∈ P and k ∈ ℕ. The block (p, k) consists of

* the *vertices* (p, k; x; c) with x ∈ ℝ and c ∈ ℤ/p, and
* the *edges* (p, k; x < y; c) with x, y ∈ ℝ, x < y and c ∈ ℤ/p.

The vertex (p, k; x; c) *touches* only the real number x, and there it has the *colour* c and the *other
end* x. The edge (p, k; x < y; c) touches x and y. At x it has the colour c and the other end y. At y it
has the colour c + 1 and the other end x. So

(1) a point of X that touches x is determined by its block, by x, and by its colour and its other end at
x.

All edges are isolated points of X. For a vertex v = (p, k; x; c) and ε > 0 let U_ε(v) consist of v and of
all edges of the block (p, k) that touch x, have the colour c at x, and have the other end z at x with |z
− x| < ε. These sets are the basic neighbourhoods of v. For an edge e we put U_ε(e) = {e}. A set U_ε(v)
contains no vertex except v. So all sets U_ε(d) are open.

*X is Hausdorff and zero-dimensional.* Let v be a vertex that touches x, and let w ≠ v be a vertex that
touches y. If x = y, then v and w differ in the block or in the colour, so U_ε(v) and U_δ(w) are disjoint
for all ε and δ. If x ≠ y, then U_ε(v) and U_δ(w) are disjoint for every ε and every δ ≤ |x − y|: a common
point would be an edge with the ends x and y, and its other end x at y would satisfy |x − y| < δ. So
different vertices have disjoint neighbourhoods. Every point outside U_ε(v) has a neighbourhood disjoint
from U_ε(v): this was shown for the vertices, and the edges are isolated. So U_ε(v) is closed. If e is an
edge, then every vertex v has a neighbourhood U_ε(v) with e ∉ U_ε(v), so {e} is open and closed.

*X is scattered.* Let A ⊂ X be nonempty. If A contains an edge, then this is an isolated point of A.
Otherwise A consists of vertices, and U₁(v) ∩ A = {v} for v ∈ A.

## 3. No selection if n is a sum of elements of P

Let n = p₁ + … + p_m with m ≥ 1 and p_i ∈ P. For x ∈ ℝ let S(x) be the set of the vertices (p_i, i; x; c)
with 1 ≤ i ≤ m and c ∈ ℤ/p_i. It has n points. Suppose that f is a continuous selection for [X]ⁿ. For x ∈
ℝ let f(S(x)) = (p_i, i; x; c) with i = i(x) and c = c(x). By the continuity of f there is a positive
integer N(x) such that f(S) ∈ U₁(f(S(x))) for every set S ∈ [X]ⁿ that is contained in the union of the
sets U_{1/N(x)}(v), v ∈ S(x), and meets each of them. Choose a rational number q(x) with |x − q(x)| <
1/(2N(x)). There are only countably many values of (i(x), c(x), N(x), q(x)), and ℝ is uncountable. So
there are two real numbers x < y with the same values i, c, N and q. Then |x − y| < 1/N.

Let S be the set of the n edges (p_j, j; x < y; b) with 1 ≤ j ≤ m and b ∈ ℤ/p_j. The edge (p_j, j; x < y;
b) lies in U_{1/N}(p_j, j; x; b) and in U_{1/N}(p_j, j; y; b + 1). So S satisfies the condition above for
x and also for y. Hence f(S) is an edge of the block (p_i, i) which has the colour c at x and also the
colour c at y. But the colours of an edge at its two ends differ by 1. This is a contradiction. So [X]ⁿ
has no continuous selection.

If n ≥ p for some p ∈ P, then [X]^p ⊂ F_n(X). So F_n(X) has no continuous selection either.

## 4. The selections

**4.1. Small changes.** Let S ⊂ X be finite and nonempty. The real numbers touched by points of S are
called the *ends* of S. Let δ > 0 be so small that |x − y| ≥ 2δ for any two different ends x, y of S. Then
the sets U_δ(d), d ∈ S, are pairwise disjoint: for two vertices of S this was shown in Section 2; and if
an edge e ∈ S belonged to U_δ(v) for a vertex v ∈ S, then the ends of e would be ends of S with a distance
smaller than δ. We say that a finite set S′ ⊂ X is *δ-near* S if it is contained in the union of the sets
U_δ(d), d ∈ S, and meets each of them. All sets in some Vietoris neighbourhood of S are δ-near S. For e ∈
S′ let π(e) be the point d ∈ S with e ∈ U_δ(d). The map π : S′ → S is onto. If S₀ is a nonempty subset of
S, then δ is small enough for S₀ too, and π⁻¹(S₀) is δ-near S₀.

(2) Let y be an end of S and e ∈ S′. Then e touches y if and only if π(e) touches y. In this case e and
π(e) have the same colour at y, and their other ends at y differ by less than δ.

(3) Suppose that e ∈ S′ touches z and that z is not an end of S. Then π(e) is a vertex, it touches a real
number x with 0 < |z − x| < δ, and e is an edge with the ends x and z.

Both are clear if π(e) = e. Otherwise π(e) is a vertex that touches some x, and e is an edge that touches
x, has the same colour at x as π(e), and has the other end z′ at x with 0 < |z′ − x| < δ. Since x is an
end of S, z′ is not an end of S. This gives (2) and (3).

**4.2. The first star.** For a finite set S ⊂ X and y ∈ ℝ let S_y be the set of all points of S that touch
y. We call y a *top* of S if S_y is not empty and is not a proper subset of any S_z, z ∈ ℝ. If S is finite
and not empty, then it has a top (take y such that S_y has as many points as possible), and it has only
finitely many tops. Let t(S) be the least top of S, and let T(S) = S_{t(S)}.

**Lemma 1.** Let S′ be δ-near S, with δ as in 4.1, and let t = t(S), t′ = t(S′). Then T(S′) = π⁻¹(T(S)).
Moreover, either t′ = t, or t′ < t, all points of T(S) are vertices, and all points of T(S′) are edges
with the ends t′ and t.

*Proof.* If y is an end of S, then S′_y = π⁻¹(S_y) by (2), and this set is not empty. Let z be a real
number that is not an end of S, with S′_z ≠ ∅. By (3) every e ∈ S′_z touches an end x of S with |z − x| <
δ. By the choice of δ this x is the same for all e ∈ S′_z. So S′_z ⊂ S′_x.

We claim that an end y of S is a top of S if and only if it is a top of S′. Let y be a top of S and S′_y ⊂
S′_z. If z is an end of S, then S_y ⊂ S_z because π is onto. So S_y = S_z and S′_y = S′_z. If z is not an
end of S, then S′_y ⊂ S′_z ⊂ S′_x for some end x of S. By the first case S′_y = S′_x, so S′_y = S′_z.
Conversely let y be a top of S′ and S_y ⊂ S_z. Then z is an end of S, S′_y ⊂ S′_z, so S′_y = S′_z and S_y
= S_z.

So t is a top of S′, and t′ ≤ t. If t′ is an end of S, then it is a top of S, so t ≤ t′ and t′ = t. Then
T(S′) = π⁻¹(T(S)). If t′ is not an end of S, then there is an end x of S with 0 < |t′ − x| < δ and S′_{t′}
⊂ S′_x. As t′ is a top of S′, S′_{t′} = S′_x. So x is a top of S′, hence of S, and t′ ≤ t ≤ x. Since |t′ −
x| < δ, also |t − x| < δ, so t = x. Hence T(S′) = S′_t = π⁻¹(S_t) = π⁻¹(T(S)) and t′ < t. By (3), and
because x = t is the only end of S with |t′ − x| < δ, all points of T(S′) are edges with the ends t′ and
t, and their images under π are vertices. Since π is onto, all points of T(S) are vertices. ∎

**4.3. The choice in a star.** Let p ∈ P. For b ∈ ℤ/p and a nonempty set R ⊂ ℤ/p let c(b, R) = b + j,
where j ≥ 0 is the least integer with b + j ∈ R. Then c(b, R) ∈ R and

(4) c(b + a, R + a) = c(b, R) + a for every a ∈ ℤ/p.

Let S be a nonempty finite subset of one block (p, k). Let t = t(S), T = T(S), and let R be the set of the
colours at t of the points of T. We use two values of b:

* if p does not divide |T|, let b₁(S) = (1/|T|) · Σ_{d ∈ T} (colour of d at t), an element of ℤ/p;
* if |S| < p, let b₂(S) = (1/|R|) · Σ_{i ∈ R} i; note that 1 ≤ |R| ≤ |S| < p.

For i = 1, 2 let g_i(S) be the point of T that has the colour c(b_i(S), R) at t and, among all such
points, the least other end at t. By (1) there is exactly one such point.

**Lemma 2.** Let S be a nonempty finite subset of the block (p, k), and let S′ be δ-near S, with δ as in
4.1.

* If |S′| = |S| and p does not divide |T(S)|, then |T(S′)| = |T(S)| and g₁(S′) ∈ U_δ(g₁(S)).
* If |S| < p and |S′| < p, then g₂(S′) ∈ U_δ(g₂(S)).

*Proof.* The set S′ is contained in the block (p, k). In the first part π is a bijection, and Lemma 1
gives |T(S′)| = |T(S)|. Let t = t(S), t′ = t(S′), let R, b be as above for S, and R′, b′ for S′. Let d =
g_i(S), d′ = g_i(S′) and c = c(b, R). We have to show that π(d′) = d.

*First case: t′ = t.* By (2) and Lemma 1 the points e and π(e) have the same colour at t for every e ∈
T(S′). So R′ = R. Also b′ = b: for b₂ this is clear, and for b₁ it holds because π is a bijection from
T(S′) to T(S). Hence d′ has the colour c at t. The point d″ = π(d′) belongs to T(S) and has the colour c
at t. Let o(e) be the other end of e at t. By the choice of d we have o(d) ≤ o(d″). There is e ∈ S′ with
π(e) = d. It belongs to T(S′) and has the colour c at t, so o(d′) ≤ o(e). By (2) we get o(d″) < o(d′) + δ
≤ o(e) + δ < o(d) + 2δ. Since d and d″ are points of S, o(d) and o(d″) are ends of S. So they are equal.
By (1), d″ = d.

*Second case: t′ < t.* By Lemma 1 all points of T(S) are vertices that touch t, and all points of T(S′)
are edges with the ends t′ < t. The colour of such an edge at t′ is its colour at t minus 1. So R′ = R − 1
and b′ = b − 1, for the same reasons. By (4) the edge d′ has the colour c − 1 at t′, and so it has the
colour c at t. By (2) the vertex π(d′) has the colour c at t. So has the vertex d. By (1), π(d′) = d. ∎

**4.4. The selection for (a).** Suppose that n is not a sum of elements of P. Fix an enumeration of all
blocks. Let S ∈ [X]ⁿ. The number n is the sum of the numbers |S ∩ B| over all blocks B. If |S ∩ B| were
divisible by p for every block B = (p, k), then n would be a sum of elements of P. So there is a first
block B = (p, k) such that p does not divide |S ∩ B|. Put S₀ = S ∩ B. If p divides |T(S₀)|, then replace
S₀ by S₀ \ T(S₀); the number of its points is again not divisible by p, and it is not empty. After
finitely many steps p does not divide |T(S₀)|. Then put f(S) = g₁(S₀).

*f is continuous.* Let S ∈ [X]ⁿ, and let δ be as in 4.1. Let S′ ∈ [X]ⁿ be δ-near S. Then π : S′ → S is a
bijection, and π(e) lies in the same block as e. So |S′ ∩ B| = |S ∩ B| for every block B. Hence the same
block is used for S′ and S, and S′₀ = π⁻¹(S₀) in the beginning. If S′₀ = π⁻¹(S₀), then S′₀ is δ-near S₀,
and T(S′₀) = π⁻¹(T(S₀)) by Lemma 1. So p divides |T(S′₀)| if and only if it divides |T(S₀)|, and S′₀ \
T(S′₀) = π⁻¹(S₀ \ T(S₀)). So the number of steps is the same for S′ and S, and in the end Lemma 2 gives
f(S′) ∈ U_δ(f(S)). As δ can be made as small as we like, f is continuous at S.

**4.5. The selection for (b).** Let n < min P. For S ∈ F_n(X) let B = (p, k) be the first block that meets
S, and put f(S) = g₂(S ∩ B). This is possible because |S ∩ B| ≤ n < p. If S′ ∈ F_n(X) is δ-near S, then S′
and S meet the same blocks, S′ ∩ B is δ-near S ∩ B, and Lemma 2 gives f(S′) ∈ U_δ(f(S)). So f is
continuous. ∎

## 5. Remarks

1. The sets U_{1/m}(d), d ∈ X, m = 1, 2, …, show that X is a Moore space (regular and developable). It is
not metrizable if min P > 2: a scattered metrizable space with a continuous weak selection has continuous
selections for all F_n(X), by a theorem of N. Jiang (Theorem 6.7 of [G]). Question 48 of [G], about
metrizable spaces that need not be scattered, remains open. 2. The theorem gives a necessary condition for
implications between selections on sets of different sizes. Let A be a set of positive integers, and
suppose that every zero-dimensional scattered space X with continuous selections for [X]^a, a ∈ A, has a
continuous selection for [X]ⁿ. Then for every representation n = p₁ + … + p_m as a sum of primes some a ∈
A is a sum of elements of {p₁, …, p_m}. (Otherwise apply the theorem to P = {p₁, …, p_m}.) A. Mostowski
(Axiom of choice for finite sets, Fund. Math. 33, 1945) found a necessary condition of the same form for
implications between the axioms of choice for families of n-element sets.
