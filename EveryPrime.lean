import Mathlib

/-!
# Continuous selections for sets of `n` points: every prime is needed

For a Hausdorff space `X` consider the family `[X]ⁿ` of its subsets with exactly `n` points and the
family of its nonempty subsets with at most `n` points, with the Vietoris topology. A continuous
selection for such a family `D` is a continuous map `g : D → X` with `g S ∈ S` for every `S`.

J. A. Cruz Chapital (2022) proved: if `[X]ᵖ` has a continuous selection for every prime `p`, then
the sets with at most `n` points have a continuous selection for every `n`.

Main result, `exists_space`: for every nonempty set `P` of primes there is a zero-dimensional
scattered Hausdorff space `X` such that

* `[X]ⁿ` has a continuous selection if and only if `n` is not a sum of elements of `P`;
* the sets with at most `n` points have a continuous selection if and only if `n < p` for all
  `p ∈ P`.

Consequences: `every_prime_is_needed`, and `question_47`, `question_49`, `question_53`,
`question_54` answer the questions with these numbers in V. Gutev, *Extension of hyperspace selections*,
arXiv:2310.19085v2.

The sections follow the written proof (`PROOF.md`). Everything is proved from Mathlib. The last
lines print the axioms used.
-/

/-! ## Definitions

The next three definitions are copied unchanged from google-deepmind/formal-conjectures (Apache
License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

open TopologicalSpace Set

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def finiteFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.Nonempty ∧ s.encard ≤ n}

/-- `[X]ⁿ`: the subsets of `X` with exactly `n` points. For `n = 0` this is `{∅}`. -/
def exactFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.encard = n}

/-- `X` is scattered: every nonempty subset has a relatively isolated point. -/
def IsScattered (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, S.Nonempty → ∃ p, ∃ V : Set X, IsOpen V ∧ V ∩ S = {p}

open Topology Filter

/-! ## The proof -/

namespace EveryPrime

/-! ### The space (Section 2 of the written proof) -/

/-- A point of the space: the block is `(p, k)`; `l = r` for a vertex and `l < r` for an edge; `c`
is the colour at `l`. -/
@[ext]
structure Pt (P : Set ℕ) where
  p : ℕ
  k : ℕ
  l : ℝ
  r : ℝ
  c : ℕ
  hp : p ∈ P
  le : l ≤ r
  lt : c < p

variable {P : Set ℕ}

namespace Pt

/-- The point `e` touches the real number `y`. -/
def Touches (e : Pt P) (y : ℝ) : Prop := y = e.l ∨ y = e.r

/-- The colour of `e` at `y`. -/
noncomputable def col (q : ℕ) (e : Pt P) (y : ℝ) : ZMod q :=
  if y = e.l then (e.c : ZMod q) else (e.c : ZMod q) + 1

/-- The other end of `e` at `y`. -/
noncomputable def oth (e : Pt P) (y : ℝ) : ℝ := if y = e.l then e.r else e.l

theorem touches_oth {e : Pt P} {y : ℝ} : e.Touches (e.oth y) := by
  unfold Touches oth; split_ifs <;> simp

theorem touches_iff {e : Pt P} {x y : ℝ} (hx : e.Touches x) :
    e.Touches y ↔ y = x ∨ y = e.oth x := by
  unfold Touches oth at *
  split_ifs with h
  · subst h; rfl
  · have : x = e.r := by tauto
    subst this; tauto

/-- (1) of the written proof. -/
theorem ext_of_touches {e d : Pt P} {y : ℝ} (hp : e.p = d.p) (hk : e.k = d.k) (he : e.Touches y)
    (hd : d.Touches y) (hc : e.col e.p y = d.col e.p y) (ho : e.oth y = d.oth y) : e = d := by
  have key : e.l = d.l ∧ e.r = d.r ∧ (e.c : ZMod e.p) = d.c := by
    unfold Touches at he hd
    unfold col at hc
    unfold oth at ho
    have h1 := e.le
    have h2 := d.le
    split_ifs at hc ho with h3 h4 h4
    · exact ⟨h3 ▸ h4, ho, hc⟩
    · have h5 : y = d.r := by tauto
      exfalso; apply h4; apply le_antisymm <;> linarith
    · have h5 : y = e.r := by tauto
      exfalso; apply h3; apply le_antisymm <;> linarith
    · have h5 : y = e.r := by tauto
      have h6 : y = d.r := by tauto
      exact ⟨ho, h5 ▸ h6, by simpa using hc⟩
  obtain ⟨h1, h2, h3⟩ := key
  have h4 : e.c = d.c := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h3
    rwa [Nat.mod_eq_of_lt e.lt, Nat.mod_eq_of_lt (hp ▸ d.lt)] at this
  exact Pt.ext hp hk h1 h2 h4

/-- The basic neighbourhood of radius `ε`. -/
def ball (d : Pt P) (ε : ℝ) : Set (Pt P) :=
  {e | e = d ∨ (d.l = d.r ∧ e.p = d.p ∧ e.k = d.k ∧ e.Touches d.l ∧ e.col d.p d.l = d.c ∧
    |e.oth d.l - d.l| < ε)}

theorem self_mem_ball (d : Pt P) (ε : ℝ) : d ∈ d.ball ε := Or.inl rfl

theorem ball_mono (d : Pt P) {ε δ : ℝ} (h : ε ≤ δ) : d.ball ε ⊆ d.ball δ := by
  rintro e (h' | ⟨h1, h2, h3, h4, h5, h6⟩)
  · exact Or.inl h'
  · exact Or.inr ⟨h1, h2, h3, h4, h5, h6.trans_le h⟩

instance : TopologicalSpace (Pt P) where
  IsOpen U := ∀ d ∈ U, ∃ ε > 0, d.ball ε ⊆ U
  isOpen_univ := fun d _ => ⟨1, one_pos, subset_univ _⟩
  isOpen_inter := fun U V hU hV d hd => by
    obtain ⟨ε, hε, h1⟩ := hU d hd.1
    obtain ⟨δ, hδ, h2⟩ := hV d hd.2
    exact ⟨min ε δ, lt_min hε hδ, subset_inter ((ball_mono d (min_le_left _ _)).trans h1)
      ((ball_mono d (min_le_right _ _)).trans h2)⟩
  isOpen_sUnion := fun 𝒰 h𝒰 d hd => by
    obtain ⟨U, hU, hdU⟩ := hd
    obtain ⟨ε, hε, h1⟩ := h𝒰 U hU d hdU
    exact ⟨ε, hε, h1.trans (subset_sUnion_of_mem hU)⟩

theorem isOpen_iff {U : Set (Pt P)} : IsOpen U ↔ ∀ d ∈ U, ∃ ε > 0, d.ball ε ⊆ U := Iff.rfl

theorem touches_vertex {d : Pt P} (h : d.l = d.r) {y : ℝ} : d.Touches y ↔ y = d.l := by
  unfold Touches; rw [← h]; tauto

theorem oth_vertex {d : Pt P} (h : d.l = d.r) : d.oth d.l = d.l := by
  simp [oth, h]

theorem col_l (d : Pt P) (q : ℕ) : d.col q d.l = d.c := by simp [col]

/-- A point in the neighbourhood of a vertex which is a vertex over the same number. -/
theorem eq_of_oth {d e : Pt P} (h1 : d.l = d.r) (h2 : e.p = d.p) (h3 : e.k = d.k)
    (h4 : e.Touches d.l) (h5 : e.col d.p d.l = d.c) (h6 : e.oth d.l = d.l) : e = d := by
  refine ext_of_touches h2 h3 h4 (Or.inl rfl) ?_ ?_
  · rw [h2, h5, col_l]
  · rw [h6, oth_vertex h1]

theorem isOpen_ball (d : Pt P) {ε : ℝ} (hε : 0 < ε) : IsOpen (d.ball ε) := by
  rw [isOpen_iff]
  intro e he
  by_cases h : e.l = e.r
  · have hed : e = d := by
      rcases he with h' | ⟨h1, h2, h3, h4, h5, h6⟩
      · exact h'
      · have h7 : d.l = e.l := (touches_vertex h).1 h4
        exact eq_of_oth h1 h2 h3 h4 h5 (by rw [h7, oth_vertex h])
    exact ⟨ε, hε, hed ▸ Subset.rfl⟩
  · exact ⟨1, one_pos, fun e' he' => by
      rcases he' with h' | h'
      · exact h' ▸ he
      · exact absurd h'.1 h⟩

end Pt

open Pt

/-! ### Small changes (Section 4.1) -/

/-- `y` is an end of `S`. -/
def IsEnd (S : Finset (Pt P)) (y : ℝ) : Prop := ∃ d ∈ S, d.Touches y

/-- Different ends of `S` have distance at least `2 * δ`. -/
def Small (δ : ℝ) (S : Finset (Pt P)) : Prop :=
  0 < δ ∧ ∀ x y, IsEnd S x → IsEnd S y → |x - y| < 2 * δ → x = y

/-- `S'` is `δ`-near `S`. -/
def Near (δ : ℝ) (S S' : Finset (Pt P)) : Prop :=
  (∀ e ∈ S', ∃ d ∈ S, e ∈ d.ball δ) ∧ ∀ d ∈ S, ∃ e ∈ S', e ∈ d.ball δ

variable {δ : ℝ} {S S' : Finset (Pt P)} {d e : Pt P} {y : ℝ}

theorem Small.eq (h : Small δ S) {x y : ℝ} (hx : IsEnd S x) (hy : IsEnd S y) (hxy : |x - y| < δ) :
    x = y := h.2 x y hx hy (by linarith [h.1])

theorem Small.mono (h : Small δ S) (hS : S' ⊆ S) : Small δ S' :=
  ⟨h.1, fun x y ⟨d, hd, hx⟩ ⟨e, he, hy⟩ => h.2 x y ⟨d, hS hd, hx⟩ ⟨e, hS he, hy⟩⟩

theorem isEnd_l (hd : d ∈ S) : IsEnd S d.l := ⟨d, hd, Or.inl rfl⟩

/-- (2) of the written proof, first part. -/
theorem touches_iff_of_ball (hδ : Small δ S) (hd : d ∈ S) (he : e ∈ d.ball δ) (hy : IsEnd S y) :
    e.Touches y ↔ d.Touches y := by
  rcases he with rfl | ⟨h1, h2, h3, h4, h5, h6⟩
  · rfl
  · rw [touches_vertex h1]
    constructor
    · intro h
      rcases (touches_iff h4).1 h with h | h
      · exact h
      · exact hδ.eq hy (isEnd_l hd) (h ▸ h6)
    · rintro rfl; exact h4

/-- (2) of the written proof, second part. -/
theorem col_of_ball (he : e ∈ d.ball δ) (hy : d.Touches y) : e.col d.p y = d.col d.p y := by
  rcases he with rfl | ⟨h1, h2, h3, h4, h5, h6⟩
  · rfl
  · obtain rfl := (touches_vertex h1).1 hy
    rw [h5, col_l]

/-- (2) of the written proof, third part. -/
theorem oth_of_ball (hδ : 0 < δ) (he : e ∈ d.ball δ) (hy : d.Touches y) :
    |e.oth y - d.oth y| < δ := by
  rcases he with rfl | ⟨h1, h2, h3, h4, h5, h6⟩
  · simpa using hδ
  · obtain rfl := (touches_vertex h1).1 hy
    rwa [oth_vertex h1]

/-- (3) of the written proof. -/
theorem vertex_of_ball (hd : d ∈ S) (he : e ∈ d.ball δ) {z : ℝ} (hz : e.Touches z)
    (hzS : ¬ IsEnd S z) : d.l = d.r ∧ |z - d.l| < δ ∧ e.Touches d.l ∧ e.oth d.l = z := by
  rcases he with rfl | ⟨h1, h2, h3, h4, h5, h6⟩
  · exact absurd ⟨e, hd, hz⟩ hzS
  · rcases (touches_iff h4).1 hz with h | h
    · exact absurd (h ▸ isEnd_l hd) hzS
    · exact ⟨h1, h ▸ h6, h4, h.symm⟩

/-- Basic neighbourhoods of different points of `S` are disjoint, also if one of them is large. -/
theorem ball_disjoint (hδ : Small δ S) (hd : d ∈ S) (he : e ∈ S) {ε : ℝ} {z : Pt P}
    (h1 : z ∈ d.ball ε) (h2 : z ∈ e.ball δ) : e ∈ d.ball ε := by
  rcases h2 with rfl | ⟨a1, a2, a3, a4, a5, a6⟩
  · exact h1
  rcases h1 with rfl | ⟨b1, b2, b3, b4, b5, b6⟩
  · left
    refine (eq_of_oth a1 a2 a3 a4 a5 ?_).symm
    exact hδ.eq ⟨z, hd, touches_oth⟩ (isEnd_l he) a6
  · left
    have h : d.l = e.l := by
      rcases (touches_iff a4).1 b4 with h | h
      · exact h
      · exact hδ.eq (isEnd_l hd) (isEnd_l he) (h ▸ a6)
    have hp : e.p = d.p := a2.symm.trans b2
    refine eq_of_oth b1 hp (a3.symm.trans b3) (h ▸ Or.inl rfl) ?_ ?_
    · have a5' : z.col d.p e.l = (e.c : ZMod d.p) := by rw [← hp]; exact a5
      rw [h, col_l, ← a5', ← h, b5]
    · rw [h, oth_vertex a1]

theorem eq_of_mem_ball (hδ : Small δ S) (hd : d ∈ S) (he : e ∈ S) (h : e ∈ d.ball δ) : e = d := by
  rcases h with rfl | ⟨b1, b2, b3, b4, b5, b6⟩
  · rfl
  · exact eq_of_oth b1 b2 b3 b4 b5 (hδ.eq ⟨e, he, touches_oth⟩ (isEnd_l hd) b6)

theorem ball_unique (hδ : Small δ S) (hd : d ∈ S) (he : e ∈ S) {z : Pt P}
    (h1 : z ∈ d.ball δ) (h2 : z ∈ e.ball δ) : e = d :=
  eq_of_mem_ball hδ hd he (ball_disjoint hδ hd he h1 h2)

/-! ### The first star (4.2) -/

open Classical in
/-- The points of `S` which touch `y`. -/
noncomputable def star (S : Finset (Pt P)) (y : ℝ) : Finset (Pt P) := S.filter (·.Touches y)

theorem mem_star : d ∈ star S y ↔ d ∈ S ∧ d.Touches y := by simp [star]

/-- `y` is a top of `S`. -/
def IsTop (S : Finset (Pt P)) (y : ℝ) : Prop :=
  (star S y).Nonempty ∧ ∀ z, star S y ⊆ star S z → star S z ⊆ star S y

/-- `y` is the least top of `S`. -/
def IsFirst (S : Finset (Pt P)) (y : ℝ) : Prop := IsTop S y ∧ ∀ z, IsTop S z → y ≤ z

theorem IsTop.isEnd (h : IsTop S y) : IsEnd S y := by
  obtain ⟨d, hd⟩ := h.1
  exact ⟨d, mem_star.1 hd⟩

theorem exists_first (hS : S.Nonempty) : ∃ y, IsFirst S y := by
  classical
  let E : Finset ℝ := S.image Pt.l ∪ S.image Pt.r
  have hE : ∀ z, (star S z).Nonempty → z ∈ E := by
    rintro z ⟨d, hd⟩
    obtain ⟨hd, h | h⟩ := mem_star.1 hd
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨d, hd, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨d, hd, h.symm⟩)
  obtain ⟨d, hd⟩ := hS
  have hdl : (star S d.l).Nonempty := ⟨d, mem_star.2 ⟨hd, Or.inl rfl⟩⟩
  obtain ⟨y, hyE, hy⟩ := E.exists_max_image (fun z => (star S z).card) ⟨d.l, hE _ hdl⟩
  have htop : IsTop S y := by
    have hyn : (star S y).Nonempty :=
      Finset.card_pos.1 ((Finset.card_pos.2 hdl).trans_le (hy _ (hE _ hdl)))
    refine ⟨hyn, fun z hz => ?_⟩
    rw [Finset.eq_of_subset_of_card_le hz (hy z (hE z (hyn.mono hz)))]
  obtain ⟨y0, hy0, hmin⟩ := (E.filter (IsTop S)).exists_min_image id
    ⟨y, Finset.mem_filter.2 ⟨hyE, htop⟩⟩
  exact ⟨y0, (Finset.mem_filter.1 hy0).2, fun z hz =>
    hmin z (Finset.mem_filter.2 ⟨hE z hz.1, hz⟩)⟩

section compare
variable (hδ : Small δ S) (hn : Near δ S S')
include hδ hn

theorem star_subset_iff {y z : ℝ} (hy : IsEnd S y) (hz : IsEnd S z) :
    star S' y ⊆ star S' z ↔ star S y ⊆ star S z := by
  constructor
  · intro h d hd
    obtain ⟨hdS, hdy⟩ := mem_star.1 hd
    obtain ⟨e, he, hed⟩ := hn.2 d hdS
    have h1 := h (mem_star.2 ⟨he, (touches_iff_of_ball hδ hdS hed hy).2 hdy⟩)
    exact mem_star.2 ⟨hdS, (touches_iff_of_ball hδ hdS hed hz).1 (mem_star.1 h1).2⟩
  · intro h e he
    obtain ⟨heS, hey⟩ := mem_star.1 he
    obtain ⟨d, hdS, hed⟩ := hn.1 e heS
    have h1 := h (mem_star.2 ⟨hdS, (touches_iff_of_ball hδ hdS hed hy).1 hey⟩)
    exact mem_star.2 ⟨heS, (touches_iff_of_ball hδ hdS hed hz).2 (mem_star.1 h1).2⟩

theorem star_nonempty_iff (hy : IsEnd S y) : (star S' y).Nonempty := by
  obtain ⟨d, hdS, hdy⟩ := hy
  obtain ⟨e, he, hed⟩ := hn.2 d hdS
  exact ⟨e, mem_star.2 ⟨he, (touches_iff_of_ball hδ hdS hed ⟨d, hdS, hdy⟩).2 hdy⟩⟩

/-- A star of `S'` at a number which is not an end of `S` lies in the star at a close end. -/
theorem exists_close_end {z : ℝ} (hz : ¬ IsEnd S z) (hne : (star S' z).Nonempty) :
    ∃ x, IsEnd S x ∧ |z - x| < δ ∧ star S' z ⊆ star S' x ∧
      ∀ e ∈ S', ∀ d ∈ S, e ∈ d.ball δ → e.Touches z → d.l = x ∧ d.r = x ∧ e.oth x = z := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨heS, hez⟩ := mem_star.1 he
  obtain ⟨d, hdS, hed⟩ := hn.1 e heS
  obtain ⟨h1, h2, h3, h4⟩ := vertex_of_ball hdS hed hez hz
  have key : ∀ e' ∈ S', ∀ d' ∈ S, e' ∈ d'.ball δ → e'.Touches z →
      d'.l = d.l ∧ d'.r = d.l ∧ e'.oth d.l = z ∧ e'.Touches d.l := by
    intro e' he' d' hd' hed' hez'
    obtain ⟨a1, a2, a3, a4⟩ := vertex_of_ball hd' hed' hez' hz
    have : d'.l = d.l := by
      refine hδ.2 _ _ (isEnd_l hd') (isEnd_l hdS) ?_
      calc |d'.l - d.l| = |(z - d.l) - (z - d'.l)| := by ring_nf
        _ ≤ |z - d.l| + |z - d'.l| := abs_sub _ _
        _ < 2 * δ := by linarith
    exact ⟨this, a1 ▸ this, this ▸ a4, this ▸ a3⟩
  refine ⟨d.l, isEnd_l hdS, h2, fun e' he' => ?_, fun e' he' d' hd' h h' => ?_⟩
  · obtain ⟨heS', hez'⟩ := mem_star.1 he'
    obtain ⟨d', hdS', hed'⟩ := hn.1 e' heS'
    exact mem_star.2 ⟨heS', (key e' heS' d' hdS' hed' hez').2.2.2⟩
  · obtain ⟨a1, a2, a3, -⟩ := key e' he' d' hd' h h'
    exact ⟨a1, a2, a3⟩

theorem isTop_iff (hy : IsEnd S y) : IsTop S' y ↔ IsTop S y := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨d, hdS, hdy⟩ := hy
    refine ⟨⟨d, mem_star.2 ⟨hdS, hdy⟩⟩, fun z hz => ?_⟩
    have hzS : IsEnd S z := ⟨d, hdS, (mem_star.1 (hz (mem_star.2 ⟨hdS, hdy⟩))).2⟩
    have hy : IsEnd S y := ⟨d, hdS, hdy⟩
    exact (star_subset_iff hδ hn hzS hy).1 (h z ((star_subset_iff hδ hn hy hzS).2 hz))
  · rintro ⟨-, h⟩
    refine ⟨star_nonempty_iff hδ hn hy, fun z hz => ?_⟩
    have key : ∀ z, IsEnd S z → star S' y ⊆ star S' z → star S' z ⊆ star S' y := fun z hzS hz =>
      (star_subset_iff hδ hn hzS hy).2 (h z ((star_subset_iff hδ hn hy hzS).1 hz))
    by_cases hzS : IsEnd S z
    · exact key z hzS hz
    · obtain ⟨x, hx, -, hzx, -⟩ := exists_close_end hδ hn hzS
        ((star_nonempty_iff hδ hn hy).mono hz)
      exact hzx.trans (key x hx (hz.trans hzx))

/-- **Lemma 1.** -/
theorem star_compare {y y' : ℝ} (hy : IsFirst S y) (hy' : IsFirst S' y') :
    star S' y' = star S' y ∧ (y' = y ∨ (y' < y ∧ (∀ d ∈ S, d.Touches y → d.l = y ∧ d.r = y) ∧
      ∀ e ∈ S', e.Touches y' → e.l = y' ∧ e.r = y)) := by
  have hyS := hy.1.isEnd
  have hle : y' ≤ y := hy'.2 y ((isTop_iff hδ hn hyS).2 hy.1)
  by_cases hyS' : IsEnd S y'
  · have : y' = y := le_antisymm hle (hy.2 y' ((isTop_iff hδ hn hyS').1 hy'.1))
    exact ⟨by rw [this], Or.inl this⟩
  · obtain ⟨x, hx, hxy, hsub, hkey⟩ := exists_close_end hδ hn hyS' hy'.1.1
    have heq : star S' y' = star S' x := Finset.Subset.antisymm hsub (hy'.1.2 x hsub)
    have hxt : IsTop S' x := by
      have := hy'.1
      unfold IsTop at this ⊢
      rwa [heq] at this
    have hyx : y ≤ x := hy.2 x ((isTop_iff hδ hn hx).1 hxt)
    have hyx' : y = x := by
      refine hδ.eq hyS hx ?_
      rw [abs_sub_lt_iff] at hxy ⊢
      constructor <;> linarith [hδ.1]
    subst hyx'
    have hlt : y' < y := lt_of_le_of_ne hle fun h => hyS' (h ▸ hyS)
    refine ⟨heq, Or.inr ⟨hlt, fun d hd hdy => ?_, fun e he hey => ?_⟩⟩
    · obtain ⟨e, he, hed⟩ := hn.2 d hd
      have h1 : e ∈ star S' y := mem_star.2 ⟨he, (touches_iff_of_ball hδ hd hed hyS).2 hdy⟩
      rw [← heq] at h1
      obtain ⟨a1, a2, -⟩ := hkey e he d hd hed (mem_star.1 h1).2
      exact ⟨a1, a2⟩
    · obtain ⟨d, hd, hed⟩ := hn.1 e he
      obtain ⟨-, -, a3⟩ := hkey e he d hd hed hey
      have h1 : e.Touches y := (mem_star.1 (hsub (mem_star.2 ⟨he, hey⟩))).2
      have h2 := e.le
      unfold Pt.oth at a3
      split_ifs at a3 with h
      · exfalso; linarith
      · have : y = e.r := h1.resolve_left h
        exact ⟨a3, this.symm⟩

end compare

/-! ### The choice in a star (4.3) -/

/-- `b + j` with the least `j ≥ 0` such that `b + j ∈ R`. -/
noncomputable def pick {q : ℕ} (b : ZMod q) (R : Set (ZMod q)) : ZMod q :=
  b + (sInf {j : ℕ | b + j ∈ R} : ℕ)

theorem pick_mem {q : ℕ} [NeZero q] {b : ZMod q} {R : Set (ZMod q)} (hR : R.Nonempty) :
    pick b R ∈ R := by
  obtain ⟨i, hi⟩ := hR
  have : {j : ℕ | b + j ∈ R}.Nonempty := ⟨(i - b).val, by simpa using hi⟩
  exact Nat.sInf_mem this

/-- (4) of the written proof, for a shift by one. -/
theorem pick_shift {q : ℕ} (b : ZMod q) (R : Set (ZMod q)) :
    pick (b - 1) {i | i + 1 ∈ R} = pick b R - 1 := by
  have : {j : ℕ | b - 1 + j ∈ {i | i + 1 ∈ R}} = {j : ℕ | b + j ∈ R} := by
    ext j
    simp only [mem_ofPred_eq]
    rw [show b - 1 + (j : ZMod q) + 1 = b + j by ring]
  unfold pick
  rw [this]; ring

open Classical in
/-- The least top of `S`. -/
noncomputable def first (S : Finset (Pt P)) : ℝ := if h : ∃ y, IsFirst S y then h.choose else 0

theorem first_spec (hS : S.Nonempty) : IsFirst S (first S) := by
  have h := exists_first hS
  unfold first
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The first star of `S`. -/
noncomputable def top (S : Finset (Pt P)) : Finset (Pt P) := star S (first S)

theorem mem_top : d ∈ top S ↔ d ∈ S ∧ d.Touches (first S) := mem_star

/-- The colours in the first star. -/
def colours (q : ℕ) (S : Finset (Pt P)) : Set (ZMod q) :=
  {i | ∃ d ∈ top S, d.col q (first S) = i}

/-- The mean of the colours of the points in the first star. -/
noncomputable def mean₁ (q : ℕ) (S : Finset (Pt P)) : ZMod q :=
  (∑ d ∈ top S, d.col q (first S)) * ((top S).card : ZMod q)⁻¹

open Classical in
/-- The mean of the set of colours in the first star. -/
noncomputable def mean₂ (q : ℕ) (S : Finset (Pt P)) : ZMod q :=
  (∑ i ∈ (top S).image (fun d => d.col q (first S)), i) *
    (((top S).image fun d => d.col q (first S)).card : ZMod q)⁻¹

/-- `d` is the point chosen from the first star, if `b` is the base point for the colours. -/
def Chosen (q : ℕ) (b : ZMod q) (S : Finset (Pt P)) (d : Pt P) : Prop :=
  d ∈ top S ∧ d.col q (first S) = pick b (colours q S) ∧
    ∀ e ∈ top S, e.col q (first S) = pick b (colours q S) → d.oth (first S) ≤ e.oth (first S)

theorem exists_chosen {q : ℕ} [NeZero q] (b : ZMod q) (hS : S.Nonempty) :
    ∃ d ∈ S, Chosen q b S d := by
  classical
  obtain ⟨d0, hd0⟩ := (first_spec hS).1.1
  have hR : (colours q S).Nonempty := ⟨_, d0, hd0, rfl⟩
  obtain ⟨d1, hd1, hc1⟩ := pick_mem (b := b) hR
  obtain ⟨d, hd, hmin⟩ := ((top S).filter fun e =>
    e.col q (first S) = pick b (colours q S)).exists_min_image (fun e => e.oth (first S))
      ⟨d1, Finset.mem_filter.2 ⟨hd1, hc1⟩⟩
  obtain ⟨hd2, hc2⟩ := Finset.mem_filter.1 hd
  exact ⟨d, (mem_top.1 hd2).1, hd2, hc2, fun e he hc => hmin e (Finset.mem_filter.2 ⟨he, hc⟩)⟩

section lemma2
variable {q k : ℕ} (hδ : Small δ S) (hn : Near δ S S') (hS : S.Nonempty)
  (hB : ∀ d ∈ S, d.p = q ∧ d.k = k)
include hn hS

theorem Near.nonempty : S'.Nonempty := by
  obtain ⟨d, hd⟩ := hS
  obtain ⟨e, he, -⟩ := hn.2 d hd
  exact ⟨e, he⟩

include hδ

theorem top_compare : top S' = star S' (first S) ∧ (first S' = first S ∨ (first S' < first S ∧
    (∀ d ∈ S, d.Touches (first S) → d.l = first S ∧ d.r = first S) ∧
      ∀ e ∈ S', e.Touches (first S') → e.l = first S' ∧ e.r = first S)) :=
  star_compare hδ hn (first_spec hS) (first_spec (hn.nonempty hS))

theorem mem_top_iff (hd : d ∈ S) (he : e ∈ S') (hed : e ∈ d.ball δ) : e ∈ top S' ↔ d ∈ top S := by
  rw [(top_compare hδ hn hS).1, mem_star, mem_top,
    touches_iff_of_ball hδ hd hed (first_spec hS).1.isEnd]
  tauto

include hB

/-- The colours of `S'` at its first end and of `S` at its first end. -/
theorem col_compare (hd : d ∈ S) (hed : e ∈ d.ball δ) (heT : e ∈ top S') :
    e.col q (first S) = d.col q (first S) ∧
    ((first S' = first S ∧ e.col q (first S') = d.col q (first S)) ∨
     (first S' < first S ∧ e.col q (first S') + 1 = d.col q (first S))) := by
  have hdT := (mem_top_iff hδ hn hS hd (mem_top.1 heT).1 hed).1 heT
  have h1 : e.col q (first S) = d.col q (first S) := by
    rw [← (hB d hd).1]; exact col_of_ball hed (mem_top.1 hdT).2
  refine ⟨h1, ?_⟩
  rcases (top_compare hδ hn hS).2 with h | ⟨h, -, h3⟩
  · left; exact ⟨h, by rw [h, h1]⟩
  · right
    obtain ⟨h4, h5⟩ := h3 e (mem_top.1 heT).1 (mem_top.1 heT).2
    refine ⟨h, ?_⟩
    rw [← h1]
    unfold Pt.col
    rw [ite_eq_left h4.symm, ite_eq_right]
    rw [h4]; exact h.ne'

theorem colours_compare : (first S' = first S ∧ colours q S' = colours q S) ∨
    (first S' < first S ∧ colours q S' = {i | i + 1 ∈ colours q S}) := by
  have hS' := hn.nonempty hS
  rcases (top_compare hδ hn hS).2 with h | ⟨h, -⟩
  · refine Or.inl ⟨h, ?_⟩
    ext i
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨d, hd, hed⟩ := hn.1 e (mem_top.1 he).1
      refine ⟨d, (mem_top_iff hδ hn hS hd (mem_top.1 he).1 hed).1 he, ?_⟩
      rcases (col_compare hδ hn hS hB hd hed he).2 with h1 | h1
      · exact h1.2.symm
      · exact absurd h h1.1.ne
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨e, he, hed⟩ := hn.2 d (mem_top.1 hd).1
      have heT := (mem_top_iff hδ hn hS (mem_top.1 hd).1 he hed).2 hd
      refine ⟨e, heT, ?_⟩
      rcases (col_compare hδ hn hS hB (mem_top.1 hd).1 hed heT).2 with h1 | h1
      · exact h1.2
      · exact absurd h h1.1.ne
  · refine Or.inr ⟨h, ?_⟩
    ext i
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨d, hd, hed⟩ := hn.1 e (mem_top.1 he).1
      refine ⟨d, (mem_top_iff hδ hn hS hd (mem_top.1 he).1 hed).1 he, ?_⟩
      rcases (col_compare hδ hn hS hB hd hed he).2 with h1 | h1
      · exact absurd h1.1 h.ne
      · exact h1.2.symm
    · rintro ⟨d, hd, hdi⟩
      obtain ⟨e, he, hed⟩ := hn.2 d (mem_top.1 hd).1
      have heT := (mem_top_iff hδ hn hS (mem_top.1 hd).1 he hed).2 hd
      refine ⟨e, heT, ?_⟩
      rcases (col_compare hδ hn hS hB (mem_top.1 hd).1 hed heT).2 with h1 | h1
      · exact absurd h1.1 h.ne
      · have := h1.2.trans hdi
        exact add_right_cancel this

/-- **Lemma 2**: the chosen points are close. -/
theorem chosen_ball {b b' : ZMod q}
    (hb : (first S' = first S ∧ b' = b) ∨ (first S' < first S ∧ b' = b - 1)) {d' : Pt P}
    (hd : Chosen q b S d) (hd' : Chosen q b' S' d') : d' ∈ d.ball δ := by
  obtain ⟨hdT, hdc, hdm⟩ := hd
  obtain ⟨hdT', hdc', hdm'⟩ := hd'
  obtain ⟨f, hf, hdf⟩ := hn.1 d' (mem_top.1 hdT').1
  have hfT := (mem_top_iff hδ hn hS hf (mem_top.1 hdT').1 hdf).1 hdT'
  have hdS := (mem_top.1 hdT).1
  suffices h : f = d by rwa [← h]
  have hpick : (first S' = first S ∧ pick b' (colours q S') = pick b (colours q S)) ∨
      (first S' < first S ∧ pick b' (colours q S') + 1 = pick b (colours q S)) := by
    rcases colours_compare hδ hn hS hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h1, by rw [h2, h4]⟩
      · exact absurd h1 h3.ne
    · rcases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact absurd h3 h1.ne
      · exact Or.inr ⟨h1, by rw [h2, h4, pick_shift]; ring⟩
  have hfc : f.col q (first S) = pick b (colours q S) := by
    rcases (col_compare hδ hn hS hB hf hdf hdT').2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hpick with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [← h2, hdc', h4]
      · exact absurd h1 h3.ne
    · rcases hpick with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact absurd h3 h1.ne
      · rw [← h2, hdc', h4]
  have hoth : f.oth (first S) = d.oth (first S) := by
    rcases (top_compare hδ hn hS).2 with h | ⟨h, h2, -⟩
    · obtain ⟨e, he, hed⟩ := hn.2 d hdS
      have heT := (mem_top_iff hδ hn hS hdS he hed).2 hdT
      have h1 : d.oth (first S) ≤ f.oth (first S) := hdm f hfT hfc
      have h2 : d'.oth (first S') ≤ e.oth (first S') := by
        refine hdm' e heT ?_
        rcases (col_compare hδ hn hS hB hdS hed heT).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hpick with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · rw [h2, hdc, h4]
          · exact absurd h h3.ne
        · exact absurd h h1.ne
      rw [h] at h2
      have h3 := oth_of_ball hδ.1 hdf (mem_top.1 hfT).2
      have h4 := oth_of_ball hδ.1 hed (mem_top.1 hdT).2
      rw [abs_sub_lt_iff] at h3 h4
      refine hδ.2 _ _ ⟨f, hf, touches_oth⟩ ⟨d, hdS, touches_oth⟩ ?_
      rw [abs_sub_lt_iff]
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    · obtain ⟨a1, a2⟩ := h2 f hf (mem_top.1 hfT).2
      obtain ⟨b1, b2⟩ := h2 d hdS (mem_top.1 hdT).2
      unfold Pt.oth
      rw [ite_eq_left a1.symm, ite_eq_left b1.symm, a2, b2]
  have hp : f.p = q := (hB f hf).1
  refine ext_of_touches ((hB f hf).1.trans (hB d hdS).1.symm) ((hB f hf).2.trans (hB d hdS).2.symm)
    (mem_top.1 hfT).2 (mem_top.1 hdT).2 ?_ hoth
  rw [hp, hfc, hdc]

end lemma2

theorem mem_image_colours {q : ℕ} {i : ZMod q} : (open Classical in
    i ∈ (top S).image fun d => d.col q (first S)) ↔ i ∈ colours q S := by
  classical
  simp only [Finset.mem_image]; rfl

/-- The base points for the sets with less than `q` points. -/
theorem mean₂_compare {q k : ℕ} [Fact q.Prime] (hδ : Small δ S) (hn : Near δ S S') (hS : S.Nonempty)
    (hB : ∀ d ∈ S, d.p = q ∧ d.k = k) (hq : S'.card < q) :
    (first S' = first S ∧ mean₂ q S' = mean₂ q S) ∨
      (first S' < first S ∧ mean₂ q S' = mean₂ q S - 1) := by
  classical
  have hS' := hn.nonempty hS
  rcases colours_compare hδ hn hS hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h1, ?_⟩
    have : (top S').image (fun d => d.col q (first S')) =
        (top S).image fun d => d.col q (first S) := by
      ext i; rw [mem_image_colours, mem_image_colours, h2]
    unfold mean₂; rw [this]
  · refine Or.inr ⟨h1, ?_⟩
    have himg : (top S).image (fun d => d.col q (first S)) =
        ((top S').image fun d => d.col q (first S')).image (· + 1) := by
      ext i
      rw [mem_image_colours, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨i - 1, mem_image_colours.2 (by rw [h2]; simpa using hi), by ring⟩
      · rintro ⟨j, hj, rfl⟩
        have := mem_image_colours.1 hj
        rw [h2] at this
        exact this
    unfold mean₂
    rw [himg]
    generalize hR : (top S').image (fun d => d.col q (first S')) = R
    have hinj : Function.Injective fun i : ZMod q => i + 1 := add_left_injective 1
    rw [Finset.card_image_of_injective _ hinj, Finset.sum_image (hinj.injOn),
      Finset.sum_add_distrib]
    have hc : (R.card : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      have h3 : R.card ≤ S'.card := by
        rw [← hR]
        exact Finset.card_image_le.trans (Finset.card_le_card fun d hd => (mem_top.1 hd).1)
      have h4 : 0 < R.card := by
        rw [← hR]
        exact Finset.card_pos.2 ((first_spec hS').1.1.image _)
      exact Nat.not_dvd_of_pos_of_lt h4 (h3.trans_lt hq)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp
    ring

/-- If `S'` has as many points as `S`, then the points correspond one to one. -/
theorem exists_proj (hδ : Small δ S) (hn : Near δ S S') (hcard : S'.card = S.card) :
    ∃ π : Pt P → Pt P, (∀ e ∈ S', π e ∈ S ∧ e ∈ (π e).ball δ) ∧ Set.InjOn π S' ∧
      ∀ d ∈ S, ∃ e ∈ S', π e = d := by
  classical
  have h1 : ∀ e : Pt P, ∃ d, e ∈ S' → d ∈ S ∧ e ∈ d.ball δ := fun e => by
    by_cases he : e ∈ S'
    · obtain ⟨d, hd, hed⟩ := hn.1 e he
      exact ⟨d, fun _ => ⟨hd, hed⟩⟩
    · exact ⟨e, fun h => absurd h he⟩
  choose π hπ using h1
  have hsurj : ∀ d ∈ S, ∃ e ∈ S', π e = d := fun d hd => by
    obtain ⟨e, he, hed⟩ := hn.2 d hd
    exact ⟨e, he, ball_unique hδ hd (hπ e he).1 hed (hπ e he).2⟩
  have himg : S'.image π = S := by
    ext d
    rw [Finset.mem_image]
    exact ⟨fun ⟨e, he, hed⟩ => hed ▸ (hπ e he).1, hsurj d⟩
  exact ⟨π, hπ, Finset.card_image_iff.1 (by rw [himg, hcard]), hsurj⟩

/-- Corresponding parts have the same number of points. -/
theorem card_filter_eq (hδ : Small δ S) (hn : Near δ S S') (hcard : S'.card = S.card)
    {A A' : Finset (Pt P)} (hA : A ⊆ S) (hA' : A' ⊆ S')
    (h : ∀ d ∈ S, ∀ e ∈ S', e ∈ d.ball δ → (e ∈ A' ↔ d ∈ A)) {q : ℕ} (φ ψ : Pt P → ZMod q)
    (hφ : ∀ d ∈ A, ∀ e ∈ A', e ∈ d.ball δ → ψ e = φ d) :
    A'.card = A.card ∧ ∑ e ∈ A', ψ e = ∑ d ∈ A, φ d := by
  classical
  obtain ⟨π, hπ, hinj, hsurj⟩ := exists_proj hδ hn hcard
  have himg : A'.image π = A := by
    ext d
    rw [Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (h _ (hπ e (hA' he)).1 e (hA' he) (hπ e (hA' he)).2).1 he
    · intro hd
      obtain ⟨e, he, hed⟩ := hsurj d (hA hd)
      exact ⟨e, (h d (hA hd) e he (hed ▸ (hπ e he).2)).2 hd, hed⟩
  have hinj' : Set.InjOn π A' := hinj.mono fun e he => hA' he
  constructor
  · rw [← himg, Finset.card_image_of_injOn hinj']
  · rw [← himg, Finset.sum_image hinj']
    refine Finset.sum_congr rfl fun e he => ?_
    exact hφ (π e) (himg ▸ Finset.mem_image_of_mem π he) e he (hπ e (hA' he)).2

theorem top_subset : top S ⊆ S := fun _ hd => (mem_top.1 hd).1

/-- The base points for the sets with a fixed number of points. -/
theorem mean₁_compare {q k : ℕ} [Fact q.Prime] (hδ : Small δ S) (hn : Near δ S S') (hS : S.Nonempty)
    (hB : ∀ d ∈ S, d.p = q ∧ d.k = k) (hcard : S'.card = S.card) :
    (top S').card = (top S).card ∧ (¬ q ∣ (top S).card →
      (first S' = first S ∧ mean₁ q S' = mean₁ q S) ∨
        (first S' < first S ∧ mean₁ q S' = mean₁ q S - 1)) := by
  have key := fun φ ψ hφ => card_filter_eq hδ hn hcard top_subset top_subset
    (fun d hd e he hed => mem_top_iff hδ hn hS hd he hed) (q := q) φ ψ hφ
  have hc := (key (fun _ => 0) (fun _ => 0) (fun _ _ _ _ _ => rfl)).1
  refine ⟨hc, fun hq => ?_⟩
  have hq' : ((top S).card : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  rcases (top_compare hδ hn hS).2 with h | ⟨h, -⟩
  · refine Or.inl ⟨h, ?_⟩
    have := (key (fun d => d.col q (first S)) (fun e => e.col q (first S')) fun d hd e he hed => by
      rcases (col_compare hδ hn hS hB (top_subset hd) hed he).2 with h1 | h1
      · exact h1.2
      · exact absurd h h1.1.ne).2
    unfold mean₁; rw [this, hc]
  · refine Or.inr ⟨h, ?_⟩
    have := (key (fun d => d.col q (first S)) (fun e => e.col q (first S') + 1)
      fun d hd e he hed => by
      rcases (col_compare hδ hn hS hB (top_subset hd) hed he).2 with h1 | h1
      · exact absurd h1.1 h.ne
      · exact h1.2).2
    unfold mean₁
    rw [← this, hc, Finset.sum_add_distrib, Finset.sum_const, hc, nsmul_eq_mul, mul_one]
    field_simp
    ring

/-! ### The recursion (4.4) -/

open Classical in
/-- `Sel q S d`: the point `d` is chosen from `S` in finitely many steps. -/
inductive Sel (q : ℕ) : Finset (Pt P) → Pt P → Prop
  | base (S : Finset (Pt P)) (d : Pt P) : ¬ q ∣ (top S).card → Chosen q (mean₁ q S) S d → Sel q S d
  | step (S : Finset (Pt P)) (d : Pt P) : q ∣ (top S).card → Sel q (S \ top S) d → Sel q S d

theorem exists_sel {q : ℕ} [NeZero q] (n : ℕ) :
    ∀ S : Finset (Pt P), S.card = n → ¬ q ∣ S.card → ∃ d ∈ S, Sel q S d := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hq
    have hS : S.Nonempty := by
      rw [← Finset.card_pos]
      exact Nat.pos_of_ne_zero fun h => hq (h ▸ dvd_zero q)
    by_cases h : q ∣ (top S).card
    · have h1 := Finset.card_sdiff_add_card_eq_card (top_subset (S := S))
      have h2 : 0 < (top S).card := Finset.card_pos.2 (first_spec hS).1.1
      obtain ⟨d, hd, hsel⟩ := ih (S \ top S).card (by omega) (S \ top S) rfl fun h3 =>
        hq (h1 ▸ dvd_add h3 h)
      exact ⟨d, (Finset.mem_sdiff.1 hd).1, Sel.step S d h hsel⟩
    · obtain ⟨d, hd, hc⟩ := exists_chosen (mean₁ q S) hS
      exact ⟨d, hd, Sel.base S d h hc⟩

theorem sel_ball {q k : ℕ} [Fact q.Prime] (h : Sel q S d) : ∀ (S' : Finset (Pt P)) (d' : Pt P),
    Small δ S → Near δ S S' → (∀ d ∈ S, d.p = q ∧ d.k = k) → S'.card = S.card → Sel q S' d' →
      d' ∈ d.ball δ := by
  classical
  induction h with
  | base S d hq hd =>
    intro S' d' hδ hn hB hcard h'
    have hS : S.Nonempty := ⟨d, (mem_top.1 hd.1).1⟩
    obtain ⟨h1, h2⟩ := mean₁_compare hδ hn hS hB hcard
    cases h' with
    | base _ _ hq' hd' => exact chosen_ball hδ hn hS hB (h2 hq) hd hd'
    | step _ _ hq' hd' => exact absurd (h1 ▸ hq') hq
  | step S d hq hd ih =>
    intro S' d' hδ hn hB hcard h'
    have hS : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      have : ∀ S d, Sel q S d → d ∈ (S : Finset (Pt P)) := by
        intro S d h
        induction h with
        | base S d _ hd => exact (mem_top.1 hd.1).1
        | step S d _ _ ih => exact (Finset.mem_sdiff.1 ih).1
      simpa using this _ _ hd
    obtain ⟨h1, -⟩ := mean₁_compare hδ hn hS hB hcard
    cases h' with
    | base _ _ hq' hd' => exact absurd (h1 ▸ hq) hq'
    | step _ _ hq' hd' =>
      refine ih (S' \ top S') d' (hδ.mono Finset.sdiff_subset) ⟨fun e he => ?_, fun d hd => ?_⟩
        (fun d hd => hB d (Finset.mem_sdiff.1 hd).1) ?_ hd'
      · obtain ⟨he1, he2⟩ := Finset.mem_sdiff.1 he
        obtain ⟨d, hd, hed⟩ := hn.1 e he1
        refine ⟨d, Finset.mem_sdiff.2 ⟨hd, fun h => he2 ?_⟩, hed⟩
        exact (mem_top_iff hδ hn hS hd he1 hed).2 h
      · obtain ⟨hd1, hd2⟩ := Finset.mem_sdiff.1 hd
        obtain ⟨e, he, hed⟩ := hn.2 d hd1
        refine ⟨e, Finset.mem_sdiff.2 ⟨he, fun h => hd2 ?_⟩, hed⟩
        exact (mem_top_iff hδ hn hS hd1 he hed).1 h
      · have h3 := Finset.card_sdiff_add_card_eq_card (top_subset (S := S))
        have h4 := Finset.card_sdiff_add_card_eq_card (top_subset (S := S'))
        omega

/-! ### From near sets to continuity -/

theorem exists_small (S : Finset (Pt P)) {ε : ℝ} (hε : 0 < ε) : ∃ δ, δ ≤ ε ∧ Small δ S := by
  classical
  let E : Finset ℝ := S.image Pt.l ∪ S.image Pt.r
  have hE : ∀ z, IsEnd S z → z ∈ E := by
    rintro z ⟨d, hd, h | h⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨d, hd, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨d, hd, h.symm⟩)
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ E, ∀ y ∈ E, |x - y| < 2 * δ → x = y := by
    rw [Finset.eventually_all]
    intro x _
    rw [Finset.eventually_all]
    intro y _
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ _ => hxy
    · have h2 : 0 < |x - y| / 2 := by
        have := abs_pos.2 (sub_ne_zero.2 hxy)
        linarith
      filter_upwards [Ioo_mem_nhdsGT h2] with δ hδ h3
      exfalso; linarith [hδ.2]
  obtain ⟨δ, h2, h3, h4⟩ := (h1.and (Ioc_mem_nhdsGT hε)).exists
  exact ⟨δ, h4, h3, fun x y hx hy => h2 x (hE x hx) y (hE y hy)⟩

instance : T2Space (Pt P) := ⟨fun d e hde => by
  classical
  obtain ⟨δ, -, hδ⟩ := exists_small {d, e} one_pos
  refine ⟨d.ball δ, e.ball δ, isOpen_ball d hδ.1, isOpen_ball e hδ.1, self_mem_ball d δ,
    self_mem_ball e δ, Set.disjoint_left.2 fun z h1 h2 => hde ?_⟩
  exact (ball_unique hδ (by simp) (by simp) h1 h2).symm⟩

theorem isClopen_ball (d : Pt P) {ε : ℝ} (hε : 0 < ε) : IsClopen (d.ball ε) := by
  classical
  refine ⟨?_, isOpen_ball d hε⟩
  rw [← isOpen_compl_iff, Pt.isOpen_iff]
  intro e he
  obtain ⟨δ, -, hδ⟩ := exists_small {d, e} one_pos
  exact ⟨δ, hδ.1, fun z h1 h2 => he (ball_disjoint hδ (by simp) (by simp) h2 h1)⟩

theorem isTopologicalBasis_isClopen : IsTopologicalBasis {U : Set (Pt P) | IsClopen U} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun U hU => hU.isOpen) fun d U hd hU => ?_
  obtain ⟨ε, hε, h⟩ := Pt.isOpen_iff.1 hU d hd
  exact ⟨d.ball ε, isClopen_ball d hε, self_mem_ball d ε, h⟩

theorem isScattered : IsScattered (Pt P) := by
  intro A hA
  by_cases h : ∃ d ∈ A, d.l ≠ d.r
  · obtain ⟨d, hd, hlr⟩ := h
    refine ⟨d, d.ball 1, isOpen_ball d one_pos, Set.Subset.antisymm ?_ ?_⟩
    · rintro e ⟨he | he, -⟩
      · exact he
      · exact absurd he.1 hlr
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨self_mem_ball _ 1, hd⟩
  · push Not at h
    obtain ⟨d, hd⟩ := hA
    refine ⟨d, d.ball 1, isOpen_ball d one_pos, Set.Subset.antisymm ?_ ?_⟩
    · rintro e ⟨he | ⟨h1, h2, h3, h4, h5, h6⟩, heA⟩
      · exact he
      · have h7 : d.l = e.l := (touches_vertex (h e heA)).1 h4
        exact eq_of_oth h1 h2 h3 h4 h5 (by rw [h7, oth_vertex (h e heA)])
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨self_mem_ball _ 1, hd⟩

section vietoris
attribute [local instance] TopologicalSpace.vietoris

theorem eventually_near (hδ : 0 < δ) (S : Finset (Pt P)) :
    ∀ᶠ A in 𝓝 (S : Set (Pt P)), ∀ S' : Finset (Pt P), (S' : Set (Pt P)) = A → Near δ S S' := by
  have h1 : IsOpen (⋃ d ∈ S, d.ball δ) := isOpen_biUnion fun d _ => isOpen_ball d hδ
  have h2 : (S : Set (Pt P)) ⊆ ⋃ d ∈ S, d.ball δ := fun d hd =>
    mem_iUnion₂.2 ⟨d, hd, self_mem_ball d δ⟩
  have h3 : ∀ᶠ A in 𝓝 (S : Set (Pt P)), ∀ d ∈ S, (A ∩ d.ball δ).Nonempty := by
    rw [Finset.eventually_all]
    intro d hd
    exact (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (isOpen_ball d hδ)).mem_nhds
      ⟨d, hd, self_mem_ball d δ⟩
  filter_upwards [h1.powerset_vietoris.mem_nhds h2, h3] with A hA hA' S' hS'
  subst hS'
  refine ⟨fun e he => ?_, fun d hd => ?_⟩
  · obtain ⟨d, hd, hed⟩ := mem_iUnion₂.1 (hA he)
    exact ⟨d, hd, hed⟩
  · obtain ⟨e, he, hed⟩ := hA' d hd
    exact ⟨e, he, hed⟩

/-- A stable choice from the finite sets of a family is a continuous selection. -/
theorem hasSelection_of_rel [Nonempty (Pt P)] {D : Set (Set (Pt P))} (hfin : ∀ A ∈ D, A.Finite)
    (R : Finset (Pt P) → Pt P → Prop)
    (h1 : ∀ S : Finset (Pt P), (S : Set (Pt P)) ∈ D → ∃ d ∈ S, R S d)
    (h2 : ∀ S S' : Finset (Pt P), (S : Set (Pt P)) ∈ D → (S' : Set (Pt P)) ∈ D → ∀ δ, Small δ S →
      Near δ S S' → ∀ d d', R S d → R S' d' → d' ∈ d.ball δ) : HasSelection D := by
  classical
  have h3 : ∀ A : Set (Pt P), ∃ d, A ∈ D →
      d ∈ A ∧ ∀ S : Finset (Pt P), (S : Set (Pt P)) = A → R S d := by
    intro A
    by_cases hA : A ∈ D
    · obtain ⟨d, hd, hR⟩ := h1 (hfin A hA).toFinset (by simpa using hA)
      refine ⟨d, fun _ => ⟨by simpa using hd, fun S hS => ?_⟩⟩
      have : S = (hfin A hA).toFinset := by ext x; simp [← hS]
      rwa [this]
    · exact ⟨Classical.arbitrary _, fun h => absurd h hA⟩
  choose f hf using h3
  refine ⟨f, ?_, fun A hA => (hf A hA).1⟩
  intro A hA
  obtain ⟨S, rfl⟩ := (hfin A hA).exists_finset_coe
  rw [ContinuousWithinAt, tendsto_nhds]
  intro U hU hfU
  obtain ⟨ε, hε, hεU⟩ := Pt.isOpen_iff.1 hU _ hfU
  obtain ⟨δ, hδε, hδ⟩ := exists_small S hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_near hδ.1 S), self_mem_nhdsWithin]
    with A hn hAD
  obtain ⟨S', rfl⟩ := (hfin A hAD).exists_finset_coe
  exact hεU (ball_mono _ hδε (h2 S S' hA hAD δ hδ (hn S' rfl) _ _ ((hf _ hA).2 S rfl)
    ((hf _ hAD).2 S' rfl)))

end vietoris

/-! ### The selections (4.4 and 4.5) -/

open Classical in
/-- The points of `S` in the block with the number `m`. -/
noncomputable def part (S : Finset (Pt P)) (m : ℕ) : Finset (Pt P) :=
  S.filter fun d => d.p = m.unpair.1 ∧ d.k = m.unpair.2

theorem mem_part {m : ℕ} : d ∈ part S m ↔ d ∈ S ∧ d.p = m.unpair.1 ∧ d.k = m.unpair.2 := by
  simp [part]

theorem block_of_ball (he : e ∈ d.ball δ) : e.p = d.p ∧ e.k = d.k := by
  rcases he with rfl | ⟨h1, h2, h3, -⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨h2, h3⟩

theorem near_part (hn : Near δ S S') (m : ℕ) : Near δ (part S m) (part S' m) := by
  refine ⟨fun e he => ?_, fun d hd => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mem_part.1 he
    obtain ⟨d, hd, hed⟩ := hn.1 e h1
    obtain ⟨h4, h5⟩ := block_of_ball hed
    exact ⟨d, mem_part.2 ⟨hd, h4 ▸ h2, h5 ▸ h3⟩, hed⟩
  · obtain ⟨h1, h2, h3⟩ := mem_part.1 hd
    obtain ⟨e, he, hed⟩ := hn.2 d h1
    obtain ⟨h4, h5⟩ := block_of_ball hed
    exact ⟨e, mem_part.2 ⟨he, h4.trans h2, h5.trans h3⟩, hed⟩

theorem part_subset (m : ℕ) : part S m ⊆ S := fun _ hd => (mem_part.1 hd).1

theorem card_part (hδ : Small δ S) (hn : Near δ S S') (hcard : S'.card = S.card) (m : ℕ) :
    (part S' m).card = (part S m).card := by
  refine (card_filter_eq hδ hn hcard (part_subset m) (part_subset m) (fun d hd e he hed => ?_)
    (q := 0) (fun _ => 0) (fun _ => 0) (fun _ _ _ _ _ => rfl)).1
  obtain ⟨h4, h5⟩ := block_of_ball hed
  rw [mem_part, mem_part, h4, h5]; tauto

theorem exists_part (h : S.card ∉ AddSubmonoid.closure P) :
    ∃ m : ℕ, ¬ m.unpair.1 ∣ (part S m).card := by
  classical
  by_contra h'
  push Not at h'
  apply h
  rw [Finset.card_eq_sum_card_image (fun d => Nat.pair d.p d.k) S]
  refine AddSubmonoid.sum_mem _ fun m hm => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hm
  have h1 := h' (Nat.pair d.p d.k)
  have h2 : S.filter (fun e => Nat.pair e.p e.k = Nat.pair d.p d.k) =
      part S (Nat.pair d.p d.k) := by
    ext e; simp [part, Nat.pair_eq_pair]
  rw [h2]
  obtain ⟨t, ht⟩ := h1
  rw [ht, mul_comm, ← smul_eq_mul]
  refine AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure ?_) _
  simpa using d.hp

/-- (a), the positive part. -/
theorem hasSelection_exact [Nonempty (Pt P)] (hP : ∀ p ∈ P, p.Prime) {n : ℕ}
    (hn : n ∉ AddSubmonoid.closure P) : HasSelection (exactFamily (Pt P) n) := by
  classical
  have hcard : ∀ S : Finset (Pt P), (S : Set (Pt P)) ∈ exactFamily (Pt P) n → S.card = n := by
    intro S hS
    have : ((S : Set (Pt P)).encard) = n := hS
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  refine hasSelection_of_rel (fun A hA => ?_)
    (fun S d => Sel (sInf {m : ℕ | ¬ m.unpair.1 ∣ (part S m).card}).unpair.1
      (part S (sInf {m : ℕ | ¬ m.unpair.1 ∣ (part S m).card})) d) (fun S hS => ?_) ?_
  · have : A.encard = n := hA
    exact Set.finite_of_encard_eq_coe this
  · have h0 : {m : ℕ | ¬ m.unpair.1 ∣ (part S m).card}.Nonempty := exists_part (by rwa [hcard S hS])
    have h1 := Nat.sInf_mem h0
    generalize sInf {m : ℕ | ¬ m.unpair.1 ∣ (part S m).card} = m at h1 ⊢
    simp only [Set.mem_ofPred_eq] at h1
    have h3 : (part S m).Nonempty := by
      rw [← Finset.card_pos]
      exact Nat.pos_of_ne_zero fun h => h1 (h ▸ dvd_zero _)
    obtain ⟨d, hd⟩ := h3
    have : NeZero m.unpair.1 := ⟨by
      rw [← (mem_part.1 hd).2.1]; exact (hP _ d.hp).ne_zero⟩
    obtain ⟨e, he, hsel⟩ := exists_sel _ (part S m) rfl h1
    exact ⟨e, part_subset m he, hsel⟩
  · intro S S' hS hS' δ hδ hnear d d' hd hd'
    have hc : S'.card = S.card := (hcard S' hS').trans (hcard S hS).symm
    have h1 : {m : ℕ | ¬ m.unpair.1 ∣ (part S' m).card} =
        {m : ℕ | ¬ m.unpair.1 ∣ (part S m).card} := by
      ext m; simp only [Set.mem_ofPred_eq, card_part hδ hnear hc]
    rw [h1] at hd'
    have h0 : {m : ℕ | ¬ m.unpair.1 ∣ (part S m).card}.Nonempty := exists_part (by rwa [hcard S hS])
    have h2 := Nat.sInf_mem h0
    generalize sInf {m : ℕ | ¬ m.unpair.1 ∣ (part S m).card} = m at h2 hd hd'
    simp only [Set.mem_ofPred_eq] at h2
    have h3 : (part S m).Nonempty := by
      rw [← Finset.card_pos]
      exact Nat.pos_of_ne_zero fun h => h2 (h ▸ dvd_zero _)
    obtain ⟨e, he⟩ := h3
    have : Fact m.unpair.1.Prime := ⟨by rw [← (mem_part.1 he).2.1]; exact hP _ e.hp⟩
    exact sel_ball hd _ _ (hδ.mono (part_subset m)) (near_part hnear m)
      (fun d hd => (mem_part.1 hd).2) (card_part hδ hnear hc m) hd'

/-- (b), the positive part. -/
theorem hasSelection_finite [Nonempty (Pt P)] (hP : ∀ p ∈ P, p.Prime) {n : ℕ}
    (hn : ∀ p ∈ P, n < p) : HasSelection (finiteFamily (Pt P) n) := by
  classical
  have hcard : ∀ S : Finset (Pt P), (S : Set (Pt P)) ∈ finiteFamily (Pt P) n →
      S.Nonempty ∧ S.card ≤ n := by
    rintro S ⟨h1, h2⟩
    rw [Set.encard_coe_eq_coe_finsetCard] at h2
    exact ⟨by simpa using h1, by exact_mod_cast h2⟩
  have hex : ∀ S : Finset (Pt P), S.Nonempty → {m : ℕ | (part S m).Nonempty}.Nonempty := by
    rintro S ⟨d, hd⟩
    exact ⟨Nat.pair d.p d.k, d, mem_part.2 ⟨hd, by simp, by simp⟩⟩
  have hlt : ∀ S : Finset (Pt P), S.card ≤ n → ∀ m, (part S m).Nonempty →
      m.unpair.1.Prime ∧ (part S m).card < m.unpair.1 := by
    rintro S hS m ⟨d, hd⟩
    rw [← (mem_part.1 hd).2.1]
    exact ⟨hP _ d.hp, (Finset.card_le_card (part_subset m)).trans_lt (hS.trans_lt (hn _ d.hp))⟩
  refine hasSelection_of_rel (fun A hA => ?_)
    (fun S d => Chosen (sInf {m : ℕ | (part S m).Nonempty}).unpair.1
      (mean₂ _ (part S (sInf {m : ℕ | (part S m).Nonempty})))
      (part S (sInf {m : ℕ | (part S m).Nonempty})) d) (fun S hS => ?_) ?_
  · exact Set.finite_of_encard_le_coe hA.2
  · obtain ⟨h1, h2⟩ := hcard S hS
    have h3 := Nat.sInf_mem (hex S h1)
    generalize sInf {m : ℕ | (part S m).Nonempty} = m at h3 ⊢
    have : NeZero m.unpair.1 := ⟨(hlt S h2 m h3).1.ne_zero⟩
    obtain ⟨d, hd, hc⟩ := exists_chosen (mean₂ m.unpair.1 (part S m)) (S := part S m) h3
    exact ⟨d, part_subset m hd, hc⟩
  · intro S S' hS hS' δ hδ hnear d d' hd hd'
    obtain ⟨h1, h2⟩ := hcard S hS
    obtain ⟨h1', h2'⟩ := hcard S' hS'
    have h4 : {m : ℕ | (part S' m).Nonempty} = {m : ℕ | (part S m).Nonempty} := by
      ext m
      constructor
      · rintro ⟨e, he⟩
        obtain ⟨d, hd, -⟩ := (near_part hnear m).1 e he
        exact ⟨d, hd⟩
      · rintro ⟨d, hd⟩
        obtain ⟨e, he, -⟩ := (near_part hnear m).2 d hd
        exact ⟨e, he⟩
    rw [h4] at hd'
    have h3 := Nat.sInf_mem (hex S h1)
    generalize sInf {m : ℕ | (part S m).Nonempty} = m at h3 hd hd'
    have h3' : (part S' m).Nonempty := (near_part hnear m).nonempty h3
    have : Fact m.unpair.1.Prime := ⟨(hlt S h2 m h3).1⟩
    exact chosen_ball (hδ.mono (part_subset m)) (near_part hnear m) h3
      (fun d hd => (mem_part.1 hd).2)
      (mean₂_compare (hδ.mono (part_subset m)) (near_part hnear m) h3
        (fun d hd => (mem_part.1 hd).2) (hlt S' h2' m h3').2) hd hd'

/-! ### No selection (Section 3) -/

section negative
attribute [local instance] TopologicalSpace.vietoris

/-- A neighbourhood of a finite set in the hyperspace contains all sets which are close to it. -/
theorem exists_radius {ι : Type*} [Finite ι] (v : ι → Pt P) {O : Set (Set (Pt P))} (hO : IsOpen O)
    (hv : Set.range v ∈ O) : ∃ ε > 0, ∀ ε' ≤ ε, ∀ (φ : ι → Pt P) (σ : ι → ι),
      Function.Surjective σ → (∀ a, φ a ∈ (v (σ a)).ball ε') → Set.range φ ∈ O := by
  obtain ⟨B, hB, hvB, hBO⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.exists_subset_of_mem_open hv hO
  obtain ⟨u, ⟨hu, huo⟩, rfl⟩ := hB
  obtain ⟨h1, h2⟩ := hvB
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a, ∀ U ∈ u, v a ∈ U → (v a).ball ε ⊆ U := by
    rw [eventually_all]
    intro a
    rw [eventually_all_finite hu]
    intro U hU
    by_cases ha : v a ∈ U
    · obtain ⟨ε, hε, h⟩ := Pt.isOpen_iff.1 (huo U hU) _ ha
      filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ _
      exact (ball_mono _ hδ.2).trans h
    · exact Eventually.of_forall fun _ h => absurd h ha
  obtain ⟨ε, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
  refine ⟨ε, h5, fun ε' hε' φ σ hσ hφ => hBO ⟨?_, ?_⟩⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨U, hU, haU⟩ := h1 ⟨σ a, rfl⟩
    exact ⟨U, hU, h4 (σ a) U hU haU (ball_mono _ hε' (hφ a))⟩
  · intro U hU
    obtain ⟨_, ⟨b, rfl⟩, hbU⟩ := h2 U hU
    obtain ⟨a, rfl⟩ := hσ b
    exact ⟨φ a, ⟨a, rfl⟩, h4 (σ a) U hU hbU (ball_mono _ hε' (hφ a))⟩

variable (l : List ℕ) (hl : ∀ p ∈ l, p ∈ P)

/-- The vertices over `x` in the blocks `(lᵢ, i)`. -/
def vtx (x : ℝ) (a : Σ i : Fin l.length, Fin (l.get i)) : Pt P :=
  ⟨l.get a.1, a.1, x, x, a.2, hl _ (l.get_mem a.1), le_rfl, a.2.2⟩

/-- The edges between `x` and `y` in the blocks `(lᵢ, i)`. -/
def edge {x y : ℝ} (h : x < y) (a : Σ i : Fin l.length, Fin (l.get i)) : Pt P :=
  ⟨l.get a.1, a.1, x, y, a.2, hl _ (l.get_mem a.1), h.le, a.2.2⟩

theorem vtx_injective (x : ℝ) : Function.Injective (vtx l hl x) := by
  rintro ⟨i, c⟩ ⟨j, d⟩ h
  have h1 : i = j := Fin.ext (congrArg Pt.k h)
  subst h1
  have h2 : c = d := Fin.ext (congrArg Pt.c h)
  rw [h2]

theorem edge_injective {x y : ℝ} (h : x < y) : Function.Injective (edge l hl h) := by
  rintro ⟨i, c⟩ ⟨j, d⟩ h
  have h1 : i = j := Fin.ext (congrArg Pt.k h)
  subst h1
  have h2 : c = d := Fin.ext (congrArg Pt.c h)
  rw [h2]

theorem range_mem {φ : (Σ i : Fin l.length, Fin (l.get i)) → Pt P} (hφ : Function.Injective φ) :
    Set.range φ ∈ exactFamily (Pt P) l.sum := by
  change (Set.range φ).encard = _
  rw [hφ.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_sigma]
  congr 1
  simp only [Fintype.card_fin]
  rw [← List.sum_ofFn, List.ofFn_get]

/-- The next colour. -/
def next {p : ℕ} (c : Fin p) : Fin p := ⟨(c + 1) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt c.2)⟩

theorem next_surjective {p : ℕ} : Function.Surjective (next (p := p)) := by
  rw [← Finite.injective_iff_surjective]
  intro c d h
  have h1 : ((c : ℕ) + 1) % p = (d + 1) % p := congrArg Fin.val h
  have hc := c.2
  have hd := d.2
  apply Fin.ext
  rcases Nat.lt_or_ge (c + 1) p with h2 | h2 <;> rcases Nat.lt_or_ge (d + 1) p with h3 | h3
  · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3] at h1; omega
  · have h4 : (d : ℕ) + 1 = p := by omega
    rw [Nat.mod_eq_of_lt h2, h4, Nat.mod_self] at h1; omega
  · have h4 : (c : ℕ) + 1 = p := by omega
    rw [Nat.mod_eq_of_lt h3, h4, Nat.mod_self] at h1; omega
  · omega

theorem edge_mem_left {x y : ℝ} (h : x < y) (a : Σ i : Fin l.length, Fin (l.get i)) {ε : ℝ}
    (hε : |x - y| < ε) : edge l hl h a ∈ (vtx l hl x a).ball ε := by
  refine Or.inr ⟨rfl, rfl, rfl, Or.inl rfl, ?_, ?_⟩
  · simp [Pt.col, edge, vtx]
  · simpa [Pt.oth, edge, vtx, abs_sub_comm] using hε

theorem edge_mem_right {x y : ℝ} (h : x < y) (a : Σ i : Fin l.length, Fin (l.get i)) {ε : ℝ}
    (hε : |x - y| < ε) :
    edge l hl h a ∈ (vtx l hl y (Sigma.map id (fun _ => next) a)).ball ε := by
  refine Or.inr ⟨rfl, rfl, rfl, Or.inr rfl, ?_, ?_⟩
  · have h1 : (edge l hl h a).col (l.get a.1) y = ((a.2 : ℕ) : ZMod (l.get a.1)) + 1 := by
      unfold Pt.col
      rw [ite_eq_right]
      · rfl
      · exact h.ne'
    refine h1.trans ?_
    change _ = ((((a.2 : ℕ) + 1) % l.get a.1 : ℕ) : ZMod (l.get a.1))
    rw [ZMod.natCast_mod]
    push_cast
    rfl
  · simpa [Pt.oth, edge, vtx, h.ne', Sigma.map] using hε

include hl in
/-- (a), the negative part. -/
theorem not_hasSelection_exact (hP : ∀ p ∈ P, p.Prime) :
    ¬ HasSelection (exactFamily (Pt P) l.sum) := by
  rintro ⟨f, hf, hfm⟩
  have h1 : ∀ x : ℝ, ∃ (a : Σ i : Fin l.length, Fin (l.get i)) (N : ℕ),
      ∀ (φ : (Σ i : Fin l.length, Fin (l.get i)) → Pt P) (σ : _ → _), Function.Injective φ →
        Function.Surjective σ → (∀ b, φ b ∈ (vtx l hl x (σ b)).ball (1 / (N + 1))) →
          f (Set.range φ) ∈ (vtx l hl x a).ball 1 := by
    intro x
    have hx := range_mem l (vtx_injective l hl x)
    obtain ⟨a, ha⟩ := hfm _ hx
    have h2 := (hf _ hx).preimage_mem_nhdsWithin
      ((isOpen_ball (vtx l hl x a) one_pos).mem_nhds (ha ▸ self_mem_ball _ 1))
    rw [mem_nhdsWithin] at h2
    obtain ⟨O, hO, hxO, hOf⟩ := h2
    obtain ⟨ε, hε, h3⟩ := exists_radius _ hO hxO
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨a, N, fun φ σ hφ hσ h => hOf ⟨h3 _ hN.le φ σ hσ h, range_mem l hφ⟩⟩
  choose a N h1 using h1
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y : ℝ, (a x = a y ∧ N x = N y ∧
      ⌊x * (N x + 1)⌋ = ⌊y * (N y + 1)⌋) ∧ x < y := by
    have h2 := not_injective_uncountable_countable
      fun x : ℝ => (a x, N x, ⌊x * ((N x : ℝ) + 1)⌋)
    unfold Function.Injective at h2
    push Not at h2
    obtain ⟨x, y, h3, h4⟩ := h2
    simp only [Prod.mk.injEq] at h3
    rcases lt_or_gt_of_ne h4 with h | h
    · exact ⟨x, y, h3, h⟩
    · exact ⟨y, x, ⟨h3.1.symm, h3.2.1.symm, h3.2.2.symm⟩, h⟩
  obtain ⟨ha, hN, hfl⟩ := hxy
  have hclose : |x - y| < 1 / ((N x : ℝ) + 1) := by
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    have h3 : (0 : ℝ) < N x + 1 := by positivity
    rw [← hN, ← sub_mul, abs_mul, abs_of_pos h3] at h2
    rwa [lt_div_iff₀ h3]
  have h2 := h1 x (edge l hl hne) id (edge_injective l hl hne) Function.surjective_id
    fun b => edge_mem_left l hl hne b hclose
  have h3 := h1 y (edge l hl hne) (Sigma.map id fun _ => next) (edge_injective l hl hne)
    (Function.surjective_id.sigma_map fun _ => next_surjective)
    fun b => edge_mem_right l hl hne b (hN ▸ hclose)
  obtain ⟨b, hb⟩ := hfm _ (range_mem l (edge_injective l hl hne))
  rw [← hb] at h2 h3
  rw [← ha] at h3
  have h4 : (edge l hl hne b).col (l.get (a x).1) x = ((a x).2 : ℕ) := by
    rcases h2 with h2 | h2
    · exact absurd ((congrArg Pt.l h2).trans (congrArg Pt.r h2).symm) hne.ne
    · exact h2.2.2.2.2.1
  have h5 : (edge l hl hne b).col (l.get (a x).1) y = ((a x).2 : ℕ) := by
    rcases h3 with h3 | h3
    · exact absurd ((congrArg Pt.l h3).trans (congrArg Pt.r h3).symm) hne.ne
    · exact h3.2.2.2.2.1
  have h6 : (edge l hl hne b).col (l.get (a x).1) y =
      (edge l hl hne b).col (l.get (a x).1) x + 1 := by
    simp [Pt.col, edge, hne.ne']
  rw [h4, h5] at h6
  have : Fact (1 < l.get (a x).1) := ⟨(hP _ (hl _ (l.get_mem _))).one_lt⟩
  exact one_ne_zero (left_eq_add.1 h6)

end negative

/-! ### The theorem -/

theorem hasSelection_exact_iff [Nonempty (Pt P)] (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    HasSelection (exactFamily (Pt P) n) ↔ n ∉ AddSubmonoid.closure P := by
  refine ⟨fun h hn => ?_, hasSelection_exact hP⟩
  obtain ⟨l, hl, rfl⟩ := AddSubmonoid.exists_list_of_mem_closure hn
  exact not_hasSelection_exact l hl hP h

theorem hasSelection_mono {X : Type*} [TopologicalSpace X] {D E : Set (Set X)} (h : D ⊆ E) :
    HasSelection E → HasSelection D := by
  let := TopologicalSpace.vietoris X
  rintro ⟨f, hf, hfm⟩
  exact ⟨f, ContinuousOn.mono hf h, fun s hs => hfm s (h hs)⟩

theorem hasSelection_finite_iff [Nonempty (Pt P)] (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    HasSelection (finiteFamily (Pt P) n) ↔ ∀ p ∈ P, n < p := by
  refine ⟨fun h p hp => ?_, hasSelection_finite hP⟩
  by_contra hpn
  refine (hasSelection_exact_iff hP p).1 (hasSelection_mono ?_ h) (AddSubmonoid.subset_closure hp)
  intro A hA
  have h1 : A.encard = p := hA
  refine ⟨?_, ?_⟩
  · rw [← Set.encard_pos, h1]; exact_mod_cast (hP p hp).pos
  · rw [h1]; exact_mod_cast not_lt.1 hpn

end EveryPrime

open EveryPrime in
/-- **Theorem.** -/
theorem exists_space {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime) (hne : P.Nonempty) :
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧
      IsTopologicalBasis {U : Set X | IsClopen U} ∧ IsScattered X ∧
      (∀ n, HasSelection (exactFamily X n) ↔ n ∉ AddSubmonoid.closure P) ∧
      ∀ n, HasSelection (finiteFamily X n) ↔ ∀ p ∈ P, n < p := by
  obtain ⟨p, hp⟩ := hne
  have : Nonempty (Pt P) := ⟨⟨p, 0, 0, 0, 0, hp, le_rfl, (hP p hp).pos⟩⟩
  exact ⟨Pt P, inferInstance, inferInstance, isTopologicalBasis_isClopen, isScattered,
    hasSelection_exact_iff hP, hasSelection_finite_iff hP⟩

/-- No prime can be left out in the theorem of Cruz Chapital. -/
theorem every_prime_is_needed {p : ℕ} (hp : p.Prime) :
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧
      (∀ q : ℕ, q.Prime → q ≠ p → HasSelection (exactFamily X q)) ∧
      ¬ HasSelection (exactFamily X p) := by
  obtain ⟨X, hX, h1, -, -, h2, -⟩ := exists_space (P := {p}) (by rintro _ rfl; exact hp) ⟨p, rfl⟩
  refine ⟨X, hX, h1, fun q hq hqp => (h2 q).2 fun h => hqp ?_, fun h =>
    (h2 p).1 h (AddSubmonoid.subset_closure rfl)⟩
  obtain ⟨k, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 h
  exact ((Nat.prime_dvd_prime_iff_eq hp hq).1 ⟨k, by simp [mul_comm]⟩).symm

/-- The space for `P = {3}`. -/
theorem exists_space_three : ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧
    IsTopologicalBasis {U : Set X | IsClopen U} ∧ IsScattered X ∧ HasSelection (finiteFamily X 2) ∧
      HasSelection (exactFamily X 4) ∧ ¬ HasSelection (exactFamily X 3) ∧
        ¬ HasSelection (finiteFamily X 4) := by
  obtain ⟨X, hX, h1, h2, h3, h4, h5⟩ :=
    exists_space (P := {3}) (by rintro _ rfl; exact Nat.prime_three) ⟨3, rfl⟩
  refine ⟨X, hX, h1, h2, h3, (h5 2).2 (by simp), (h4 4).2 fun h => ?_, fun h =>
    (h4 3).1 h (AddSubmonoid.subset_closure rfl), fun h => ?_⟩
  · obtain ⟨k, hk⟩ := AddSubmonoid.mem_closure_singleton.1 h
    simp only [smul_eq_mul] at hk
    omega
  · have := (h5 4).1 h 3 rfl
    omega

/-- Question 47: no. -/
theorem question_47 : ¬ ∀ (X : Type) [TopologicalSpace X] [T2Space X],
    HasSelection (finiteFamily X 2) → ∀ n > 2, HasSelection (exactFamily X n) →
      HasSelection (finiteFamily X n) := by
  obtain ⟨X, _, _, -, -, h1, h2, -, h3⟩ := exists_space_three
  exact fun h => h3 (h X h1 4 (by norm_num) h2)

/-- Question 49: no. -/
theorem question_49 : ¬ ∀ (X : Type) [TopologicalSpace X] [T2Space X],
    IsTopologicalBasis {U : Set X | IsClopen U} → IsScattered X → HasSelection (finiteFamily X 2) →
      HasSelection (exactFamily X 3) := by
  obtain ⟨X, _, _, h1, h2, h3, -, h4, -⟩ := exists_space_three
  exact fun h => h4 (h X h1 h2 h3)

/-- Question 53: no. -/
theorem question_53 : ¬ ∀ (X : Type) [TopologicalSpace X] [T2Space X] (m n : ℕ), 2 ≤ n → n < m →
    HasSelection (finiteFamily X m \ finiteFamily X n) →
      ∃ k > m, HasSelection (exactFamily X k) := by
  obtain ⟨X, _, _, -, -, h1, -⟩ := exists_space (P := {2, 5})
    (by rintro _ (rfl | rfl); exacts [Nat.prime_two, Nat.prime_five]) ⟨2, by simp⟩
  have h2 : HasSelection (finiteFamily X 3 \ finiteFamily X 2) := by
    refine EveryPrime.hasSelection_mono (fun A hA => ?_) ((h1 3).2 ?_)
    · obtain ⟨⟨h2, h3⟩, h4⟩ := hA
      have h5 : ¬ A.encard ≤ (2 : ℕ) := fun h5 => h4 ⟨h2, h5⟩
      have h6 : A.encard ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top 3) h3
      obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 h6
      change A.encard = (3 : ℕ)
      rw [← hc] at h3 h5 ⊢
      norm_cast at h3 h5 ⊢
      omega
    · rw [AddSubmonoid.mem_closure_pair]
      rintro ⟨a, b, hab⟩
      simp only [smul_eq_mul] at hab
      omega
  intro h
  obtain ⟨k, hk, hs⟩ := h X 3 2 le_rfl (by norm_num) h2
  apply (h1 k).1 hs
  rw [AddSubmonoid.mem_closure_pair]
  rcases Nat.even_or_odd' k with ⟨a, rfl | rfl⟩
  · exact ⟨a, 0, by simp [mul_comm]⟩
  · exact ⟨a - 2, 1, by simp only [smul_eq_mul]; omega⟩

/-- Question 54: no. -/
theorem question_54 : ¬ ∃ n ≥ 2, ∀ (X : Type) [TopologicalSpace X] [T2Space X],
    HasSelection (finiteFamily X n) → ∀ k ≥ n, HasSelection (finiteFamily X k) := by
  rintro ⟨n, -, h⟩
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 1)
  obtain ⟨X, _, _, -, -, -, h1⟩ := exists_space (P := {p}) (by rintro _ rfl; exact hp) ⟨p, rfl⟩
  exact lt_irrefl p ((h1 p).1 (h X ((h1 n).2 (by rintro _ rfl; omega)) p (by omega)) p rfl)

#print axioms exists_space
#print axioms every_prime_is_needed
#print axioms question_47
#print axioms question_49
#print axioms question_53
#print axioms question_54
