module

public import NoAronszajn.Forcing.BranchLemmas
public import NoAronszajn.Forcing.FullSupportIterations
public import NoAronszajn.SingularSuccessors.ExcludingRanks

/-!
# From uniform to actual comparison

We come to the point where the argument of Magidor and Shelah is applied to the iterations of our
proof. Let W be an iteration with full support over a partial ordering P, and let μ be a singular
cardinal. In general W is not suitable at μ in the sense of SingularSuccessors/CofinalBranches. The
remedy is to compare its conditions in a more demanding way. The k-th step of W is defined over a
partial ordering F_k. Let F'_k be an initial part of F_k. (In the application the rest of F_k
consists of Cohen conditions, and these are the obstacle.) Let F be the iteration with the same
conditions as W in which they are compared *uniformly*, that is, at every step k the values are
compared at all conditions of F_k with the same coordinate in F'_k. We have seen in
Forcing/FullSupportIterations that F projects to W. It may well happen that F is suitable at μ
although W is not, and then trees and systems of height μ⁺ in V^W have cofinal branches in V^F. How
do they come back?

**The idea.** In general the quotient F/W is neither closed nor a union of few linked sets, but it
can be divided into two steps of this kind. Suppose that the steps of the iteration are divided as
follows. At the steps in a set `base` the uniform comparison is the actual one, and for the other
steps we have an increasing sequence of sets A_i of steps, where i < cof μ. We define a partial
ordering between F and W: here z extends z' if this is true in the sense of W, and if moreover, for
some i, all values of z outside of A_i extend those of z' uniformly.

For the step from F to this middle ordering consider the pairs (i,x), where x is a function on A_i.
If there are only μ many of these pairs, then the quotient is a union of μ many linked sets:
whatever can go wrong with a common extension happens inside of A_i, and there two conditions which
belong to the same pair agree. The step from the middle ordering to W reminds us of a reduced
product. The product of ω many partial orderings modulo finite sets is countably closed, even if
none of the factors is closed, and the reason is that a lower bound for the n-th member of a
sequence may ignore the first few coordinates. In the same way the quotient of the middle ordering
by W is closed for descending sequences along the cofinality of μ.

What could go wrong? The base P is not closed, and it may change the cofinality of μ. A descending
sequence in the quotient lives in V^W. It assigns to each pair of its members an index i such that
the comparison is uniform outside of A_i, and for a lower bound we have to be able to bound these
indices for all pairs below a given one. This is possible if the length of the sequence fits, in the
sense of `NewCofinality.FitsCofinality`: proper initial segments of sequences of ordinals along it
have to be bounded. As we have seen in SingularSuccessors/ExcludingRanks, we can get along with
lower bounds for such sequences. A second point is that the lower bound has to be compatible with
the generic filter for W. So for each step we need a value which extends the given one below a fixed
condition, and which at the same time extends the required values uniformly. This is
`exists_uniform_bound`. It uses the property `HasLowerBoundsInFilter` of
Forcing/FullSupportIterations, for requests which are made by P.

For the branch lemma we need one more thing: the quotient of the middle ordering by W should add no
new sequences of length μ. For sequences shorter than μ this follows from factorizations of F at
cofinally many cardinals a < μ, where the values outside of some A_i must not depend on the factor
with the a-c.c.; we say in this case that F factors *steadily* at a. Sequences of length μ are then
divided into cof μ many shorter ones.

The upshot is a list of three facts: `FullSupportIteration.Division.linkedPieces`,
`FullSupportIteration.Division.quotient` and `FullSupportIteration.Division.addsNoSequences`. In
SingularSuccessors/GoodSingularCardinals they are combined with the suitability of F, and we obtain
the theorem that μ is a good singular cardinal for W.

## Main definitions

* `FullSupportIteration.Division`: a division of the steps into the set `base`, the sets A_i, and
  possibly some further steps.
* `FullSupportIteration.Division.MiddleOrder`: the partial ordering between F and W, with the
  projections `FullSupportIteration.Division.toActual` to W and
  `FullSupportIteration.Division.fromUniform` from F.
* `FullSupportIteration.Division.FactorsSteadily`: the partial ordering F factors at a, and outside
  of some A_i the values do not depend on the factor with the a-c.c.

## Main results

* `Posets.addsNoSequences_succ`: from sequences of length less than μ to sequences of length μ.
* `exists_uniform_bound`: a value which extends a given one below a fixed condition, and all
  required ones uniformly.
* `FullSupportIteration.Division.linkedPieces`: the quotient of F by the middle ordering is a union
  of few linked sets.
* `FullSupportIteration.Division.quotient`: the quotient of the middle ordering by W is closed for
  names of descending sequences whose length fits.
* `FullSupportIteration.Division.addsNoSequences`: this quotient adds no new sequences of length μ.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open Posets

/-! ### Quotients which add no new sequences

Recall from Forcing/NamesAndQuotients what it means that E/C adds no new sequences of length less
than d. Now let μ be singular, and suppose that no new sequences of length less than μ are added.
Then this is also true for sequences of length μ. We divide such a sequence into cof μ many shorter
ones. Each of these belongs to V^C, so that we are left with a sequence of C-names. Its length is
cof μ < μ, and so it belongs to V^C, too.
-/

namespace Posets
variable {μ : Cardinal.{u}} {E C : Type u} [Preorder E] [Preorder C]

/-- Let μ be infinite and singular. If E/C adds no new sequences of length less than μ, then it adds
no new sequences of length μ. -/
theorem addsNoSequences_succ {π : Projection E C} (inf : ℵ₀ ≤ μ) (sing : μ.ord.cof < μ)
    (h : AddsNoSequences π μ) : AddsNoSequences π (succ μ) := by
  intro I X few f s
  have few := lt_succ_iff.mp few
  -- We divide I into sets J a with fewer than μ elements, for a < cof μ.
  obtain ⟨J, -, sJ, all⟩ := exists_small_pieces inf few
  -- Give every short list the same type. The arbitrary values outside J a play no role.
  choose _ _ d _ using fun i ↦ (f i).dense s
  let R (a : Idx μ.ord.cof) (r : E) (g : I → ElementName C X) := ∀ i ∈ J a, ∀ t ≤ r, ∀ x y,
    (f i).read t x → (g i).read (π t) y → x = y
  have lift (a : Idx μ.ord.cof) (c : E) : ∃ r ≤ c, ∃ g, R a r g := by
    obtain ⟨r, rc, g, hg⟩ := h (J a) X (sJ a) (fun i ↦ f i.val) c
    refine ⟨r, rc, fun i ↦ if hi : i ∈ J a then g ⟨i, hi⟩ else ElementName.const C (d i), ?_⟩
    intro i hi
    simpa only [dite_eq_left hi] using hg ⟨i, hi⟩
  -- The sequence of lists also has length less than μ.
  choose n hn using fun a ↦ ElementName.choose_mono (R a) (lift a)
    (fun l k i hi t ht ↦ k i hi t (ht.trans l))
  obtain ⟨r, hr, g, hg⟩ := h _ _ ((mk_ord_toType _).trans_lt sing) n s
  choose v hv using all
  refine ⟨r, hr, fun i ↦ (g (v i)).bind (fun φ ↦ φ i), ?_⟩
  rintro i t ht x y hx ⟨φ, hφ, hy⟩
  obtain ⟨t', ht', ψ, hψ⟩ := (n (v i)).dense t
  obtain rfl := hg _ t' (ht'.trans ht) _ _ hψ ((g _).mono (π.mono ht') hφ)
  exact hn _ t' ψ hψ i (hv i) t' le_rfl x y ((f i).mono ht' hx) ((ψ i).mono (π.mono ht') hy)

end Posets

/-! ### A value below a given one, and uniformly below others

We consider a single coordinate. Let U be a C-name for a partial ordering of V, and let N be an
initial part of C. We are given a condition w₀, a value z₀ and fewer than κ further values v_a,
which are requested by the conditions of a factor P₁ of N. We assume that they are directed in the
uniform sense, and that below w₀ every extension of z₀ is compatible with each v_a that is
requested. We look for a value u which w₀ forces to extend z₀, and which extends all requested v_a
uniformly, that is, at all conditions with the same coordinate in N. It exists if U has lower bounds
in the generic filter: we apply this property to the largest condition of C with the same coordinate
in N as w₀, and to the condition w₀ below it.
-/

section
open Iterations
variable {κ : Cardinal.{u}} {C N P₁ V J : Type u} [Preorder C] [Preorder N] [Preorder P₁]

/-- A value below a given one, and uniformly below others. Let U have lower bounds in the generic
filter, for fewer than κ requests over P₁. Let fewer than κ values v a be given, where D a is the
set of those conditions of P₁ which request v a. Suppose that the requested values are directed at
all conditions below the projection of w₀ to N, in the uniform sense (`act`), and that at the
conditions below w₀ every extension of z₀ is compatible with the requested values (`step`). Then
there is u which w₀ forces to extend z₀, and which extends every requested v a uniformly, at the
conditions below the projection of w₀ to N. -/
theorem exists_uniform_bound (U : PosetName C V) (e : InitialPart N C)
    (ζ : Posets.Projection N P₁) (bounds : HasLowerBoundsInFilter κ (e.take.comp ζ) U)
    (few : #J < κ) (v : J → V) (D : J → P₁ → Prop) (Dm : KeptByExtensions D) (w₀ : C) (z₀ : V)
    (act : ∀ m ≤ e.take w₀, ∀ a b, D a (ζ m) → D b (ζ m) → ∃ q ≤ m, ∃ k, D k (ζ q) ∧
      (U.initial e).le q (v k) (v a) ∧ (U.initial e).le q (v k) (v b))
    (step : ∀ a, ∀ w ≤ w₀, D a (ζ (e.take w)) → U.Inserts w z₀ (v a)) :
    ∃ u, U.le w₀ u z₀ ∧ ∀ a, ∀ m ≤ e.take w₀, D a (ζ m) → (U.initial e).le m u (v a) := by
  obtain ⟨u, hu, uz⟩ := bounds True (e.put (e.take w₀)) w₀ (e.above _) J few v D Dm (by
      intro w hw a b ha hb
      obtain ⟨m, hm, k, hk, h₁, h₂⟩ := act _ (e.iff.mp hw) a b ha hb
      obtain ⟨w', hw', l⟩ := e.take.lift w m hm
      exact ⟨w', hw', k, Dm k (ζ.mono l) hk, U.mono (e.iff.mpr l) h₁, U.mono (e.iff.mpr l) h₂⟩) z₀
    fun _ w hw a d ↦ ⟨fun n ↦ (n trivial).elim, fun _ ↦ step a w hw d⟩
  refine ⟨u, uz trivial, fun a m hm d ↦ hu (e.put m) (e.mono hm) a ?_⟩
  change D a (ζ (e.take (e.put m)))
  rw [e.read]
  exact d

end

namespace FullSupportIteration
open Iterations
variable {P X : Type u} [Preorder P] [LinearOrder X] {V F' : X → Type u} [∀ k, Preorder (F' k)]
    {T : FullSupportIteration P X V}

/-! ### The middle ordering

Let T be an iteration with full support, and for every step k let an initial part of the partial
ordering be given over which it is defined. We compare the conditions actually or uniformly
(Forcing/FullSupportIterations), and we look for an ordering between these two.

We divide the steps. At the steps in a set `base` uniform comparison is the same as actual
comparison, and what a step sees depends only on these steps, as far as uniform comparison is
concerned. The other steps are divided by an increasing sequence of sets A_i. In the middle ordering
the comparison is actual, and it is uniform outside of one of the sets A_i.
-/

/-- A division of the steps, for uniform comparison with respect to the initial parts e k. -/
structure Division (T : FullSupportIteration P X V) (e : ∀ k, InitialPart (F' k) (T.F k))
    (δ : Cardinal.{u}) where
  base : Set X
  /-- What a step sees uniformly depends only on the steps in `base`. -/
  sees : ∀ k w q q', (∀ i ∈ base, q i = q' i) → (e k).take (T.see k w q) = (e k).take (T.see k w q')
  /-- At the steps in `base` the uniform comparison is the actual one. -/
  same : ∀ k ∈ base, ∀ {c x y}, (T.R k).le c x y → ((T.R k).initial (e k)).le ((e k).take c) x y
  A : Idx δ → Set X
  mono : Monotone A
  disjoint : ∀ i, ∀ k ∈ A i, k ∉ base
  /-- What a step in A i sees depends only on the steps in `base`. -/
  closed : ∀ i, ∀ k ∈ A i, ∀ w q q', (∀ j ∈ base, q j = q' j) → T.see k w q = T.see k w q'
  nonempty : Nonempty (Idx δ)

namespace Division
variable {e : ∀ k, InitialPart (F' k) (T.F k)} {δ : Cardinal.{u}} (D : T.Division e δ)

/-- At the step k the value of x extends that of y uniformly, at the condition c. -/
def Uniformly (_ : T.Division e δ) (k : X) (c x y : T.toName.TwoStep) : Prop :=
  ((T.R k).initial (e k)).le ((e k).take (T.see k c.1 c.2)) (x.2 k) (y.2 k)

variable {D} {k : X} {c c' x y z : T.toName.TwoStep}

/-- This relation is transitive. -/
theorem Uniformly.trans (h : D.Uniformly k c x y) (h' : D.Uniformly k c y z) :
    D.Uniformly k c x z :=
  ((T.R k).initial (e k)).trans h h'

/-- What holds uniformly at c also holds at every extension c' of c. -/
theorem Uniformly.mono (h : D.Uniformly k c x y) (l : c' ≤ c) : D.Uniformly k c' x y :=
  ((T.R k).initial (e k)).mono ((e k).take.mono (T.mono l.1 fun i _ ↦ l.2 i)) h

/-- What holds uniformly holds in the sense of W. -/
theorem Uniformly.actual (h : D.Uniformly k c x y) : (T.R k).le (T.see k c.1 c.2) (x.2 k) (y.2 k) :=
  (T.R k).mono ((e k).above _) h

/-- The property depends only on the coordinate of c in P, on the values of c at the steps in
`base`, and on the values of x and y at k. -/
theorem Uniformly.congr {x' y' : T.toName.TwoStep} (h : D.Uniformly k c x y) (h₁ : c.1 = c'.1)
    (h₂ : ∀ i ∈ D.base, c.2 i = c'.2 i) (h₃ : x.2 k = x'.2 k) (h₄ : y.2 k = y'.2 k) :
    D.Uniformly k c' x' y' := by
  unfold Uniformly
  rwa [← D.sees k c'.1 _ _ h₂, ← h₁, ← h₃, ← h₄]

variable (D)

/-- The conditions of the iteration, with the middle ordering. One condition extends another one if
it does so in W, and if, for some i, all values outside of A i are compared uniformly. -/
def MiddleOrder (_ : T.Division e δ) : Type u := P × ∀ k, V k

/-- A condition of the middle ordering, as a condition of W. -/
def MiddleOrder.toActual {D : T.Division e δ} (z : D.MiddleOrder) : T.toName.TwoStep := z

/-- The middle ordering is transitive, because the sets A i are increasing. -/
instance : Preorder D.MiddleOrder where
  le z z' := z.toActual ≤ z'.toActual ∧ ∃ i, ∀ k ∉ D.A i, D.Uniformly k z z z'
  le_refl z := ⟨le_refl z.toActual, D.nonempty.some, fun _ _ ↦ PosetName.refl _ _ _⟩
  le_trans _ _ _ h h' := by
    obtain ⟨i, hi⟩ := h.2
    obtain ⟨j, hj⟩ := h'.2
    exact ⟨h.1.trans h'.1, max i j, fun k hk ↦
      (hi k fun q ↦ hk (D.mono (le_max_left _ _) q)).trans
        ((hj k fun q ↦ hk (D.mono (le_max_right _ _) q)).mono h.1)⟩

variable [WellFoundedLT X] (rf : ∀ k, (T.R k).CanCorrectNames)

/-- The projection from the middle ordering to W. -/
def toActual : Projection D.MiddleOrder T.toName.TwoStep where
  toFun z := z
  mono _ _ l := l.1
  lift _ _ l := by
    obtain ⟨v, hv, _, _, h⟩ := exists_correction (O := ∅) (fun k _ ↦ rf k) l
    exact ⟨v, ⟨hv.trans l, D.nonempty.some, fun k _ ↦ h k (notMem_empty k) _⟩, hv⟩

/-- The image of this projection is dense; in fact both partial orderings have the same conditions.
-/
theorem toActual_onto : (D.toActual rf).HasDenseImage := fun z ↦ ⟨z, le_refl z⟩

/-- The projection from the uniform ordering F to the middle ordering. -/
def fromUniform : Projection (T.uniform e rf).toName.TwoStep D.MiddleOrder where
  toFun z := z
  mono _ _ l := ⟨(T.fromUniform e rf).mono l, D.nonempty.some, fun k _ ↦ l.2 k⟩
  lift z z' l := by
    obtain ⟨i, hi⟩ := l.2
    obtain ⟨v, hv, eq, old, h⟩ := exists_correction (O := (D.A i)ᶜ) (fun k _ ↦ rf k) l.1
    have eq' (k) (hk : k ∈ D.base) : v.2 k = z'.2 k := old k fun a ↦ D.disjoint i k a hk
    have uni (k) (hk : k ∉ D.A i) : D.Uniformly k v v z' :=
      Uniformly.congr (c := z') (x := z') (y := z') (PosetName.refl _ _ _) eq.symm
        (fun k hk ↦ (eq' k hk).symm) (old k hk).symm rfl
    refine ⟨v, ⟨eq ▸ l.1.1, fun k ↦ ?_⟩, hv, i, uni⟩
    by_cases hk : k ∈ D.A i
    · exact h k (fun q ↦ q hk) _
    exact (uni k hk).trans ((hi k hk).mono hv)

/-- Again the image is dense, since the conditions are the same. -/
theorem fromUniform_onto : (D.fromUniform rf).HasDenseImage := fun z ↦ ⟨z, le_refl z⟩

/-! ### The first step is a union of few linked sets

Consider the pairs (i,z), where z is the restriction of a condition to A_i. They serve as indices
for linked sets: whatever can go wrong with a common extension happens inside of A_i, and there two
conditions in the same set agree.
-/

/-- The pairs of an index i and a function on A i. -/
abbrev Pieces : Type u := Σ i, ∀ k : D.A i, V k

/-- The quotient of F by the middle ordering is a union of linked sets, which are indexed by the
pairs of an index i and a function on A i. If two conditions belong to the same set, we use the
given values inside of A i and the common extension outside. -/
def linkedPieces : LinkedColoring (D.fromUniform rf) D.Pieces where
  -- The set to which x belongs, as seen from v: if v extends x in the middle ordering, then the
  -- comparison is uniform outside of A i for some i, and the set is given by i and by the values of
  -- x in A i.
  paint v x := ⟨if h : D.fromUniform rf v ≤ D.fromUniform rf x then h.2.choose else D.nonempty.some,
    fun k ↦ x.2 k⟩
  merge := by
    intro v t w x y wv wt vx ty eq
    have hx := vx.2.choose_spec
    have hy := ty.2.choose_spec
    rw [dite_eq_left vx, dite_eq_left ty] at eq
    set i := vx.2.choose
    generalize ty.2.choose = j at eq hy
    obtain ⟨rfl, f⟩ := Sigma.mk.inj eq
    have agree (k) (hk : k ∈ D.A i) : x.2 k = y.2 k := congrFun (eq_of_heq f) ⟨k, hk⟩
    -- Let w be a common extension of v and t in F. The condition s which we need has the values of
    -- x inside of A i, and the values of w outside. It extends both x and y in F, and w extends it
    -- in the middle ordering.
    let s : T.toName.TwoStep := (w.1, fun k ↦ if k ∈ D.A i then x.2 k else w.2 k)
    have s₁ {k} (hk : k ∈ D.A i) : s.2 k = x.2 k := ite_eq_left hk
    have s₂ {k} (hk : k ∉ D.A i) : s.2 k = w.2 k := ite_eq_right hk
    have sb (k) (hk : k ∈ D.base) : w.2 k = s.2 k := (s₂ fun a ↦ D.disjoint i k a hk).symm
    have below {v z : (T.uniform e rf).toName.TwoStep} (wv : w ≤ v) (vz : v.1 ≤ z.1)
        (inside : ∀ k ∈ D.A i, x.2 k = z.2 k) (out : ∀ k ∉ D.A i, D.Uniformly k v v z) :
        ∀ k, D.Uniformly k s s z := by
      intro k
      by_cases hk : k ∈ D.A i
      · exact Uniformly.congr (c := s) (x := z) (y := z) (PosetName.refl _ _ _) rfl
          (fun _ _ ↦ rfl) ((s₁ hk).trans (inside k hk)).symm rfl
      have wv' : D.Uniformly k w w v := wv.2 k
      exact (wv'.trans ((out k hk).mono ((T.fromUniform e rf).mono wv))).congr rfl sb
        (s₂ hk).symm rfl
    have sx := below wv vx.1.1 (fun _ _ ↦ rfl) hx
    refine ⟨s, ⟨wv.1.trans vx.1.1, sx⟩, ⟨wt.1.trans ty.1.1, below wt ty.1.1 agree hy⟩, ?_, i,
      fun k hk ↦ Uniformly.congr (D := D) (c := w) (x := w) (y := w) (PosetName.refl _ _ _) rfl
        (fun _ _ ↦ rfl) rfl (s₂ hk).symm⟩
    have wx := ((T.fromUniform e rf).mono wv).trans vx.1
    refine ⟨le_rfl, fun k ↦ ?_⟩
    by_cases hk : k ∈ D.A i
    · exact (s₁ hk).symm ▸ wx.2 k
    exact (s₂ hk).symm ▸ (T.R k).refl _ _

/-! ### The second step is closed

We show that the quotient of the middle ordering by W is closed for names of descending sequences.
Suppose that P is small and that V^W has the same short sequences as V^P. Let a sequence of
conditions x_j be given which descends in the quotient. For j < j' there is an index i(j,j') such
that x_j' extends x_j uniformly outside of A_i(j,j') and `base`. Since the length of the sequence
fits, there are indices l(j') which bound all i(j,j') with j < j'. We may assume that the conditions
x_j and the indices l(j) are given by P-names. Now we look for a function u such that u(k) extends
x_j(k) uniformly for all j with k outside of A_l(j). The set of these j is decided by P, and the
corresponding values x_j(k) form a descending sequence. So `exists_uniform_bound` gives u(k), for
every step k separately. At the steps in `base` nothing has to be done: there we only need what is
true in the sense of W.
-/

open NewCofinality

/-- The quotient of the middle ordering by W is closed for names of descending sequences whose
length fits δ. Here δ is infinite, and we assume the following, for some κ > δ. What a step sees
uniformly projects to P (`root`), and P has fewer than κ elements. The steps outside of `base` have
lower bounds in the generic filter, for fewer than κ requests over P. Finally, V^P has all sequences
of length δ in V^W. Nothing is assumed about the cofinality of δ in V^W. -/
def quotient {κ : Cardinal.{u}} (inf : ℵ₀ ≤ δ) (dκ : δ < κ) (root : ∀ k, Projection (F' k) P)
    (fac : ∀ k w q, root k ((e k).take (T.see k w q)) = w) (few : #P < κ)
    (bounds : ∀ k ∉ D.base, HasLowerBoundsInFilter κ ((e k).take.comp (root k)) (T.R k))
    (reads : AddsNoSequences T.toName.fst (succ δ)) :
    SequenceClosedQuotient δ (D.toActual rf) where
  le c x y := ∀ r ≤ c, r ≤ x.toActual → ∀ r' ≤ r, ∃ t ≤ r', t ≤ y.toActual ∧
    ∃ i, ∀ k ∉ D.A i, k ∉ D.base → D.Uniformly k t x y
  trans := by
    intro c x y z h g r hr hx r' hr'
    obtain ⟨t, ht, ty, i, hi⟩ := h r hr hx r' hr'
    obtain ⟨s, hs, sz, j, hj⟩ := g t (ht.trans (hr'.trans hr)) ty t le_rfl
    exact ⟨s, hs.trans ht, sz, max i j, fun k hk hb ↦
      ((hi k (fun q ↦ hk (D.mono (le_max_left _ _) q)) hb).mono hs).trans
        (hj k (fun q ↦ hk (D.mono (le_max_right _ _) q)) hb)⟩
  mono l h r hr := h r (hr.trans l)
  dense := by
    intro c x y h r hr hx r' hr'
    obtain ⟨t, ht, g⟩ := h r' (hr'.trans hr)
    obtain ⟨s, hs, rest⟩ := g t le_rfl (ht.trans (hr'.trans hx)) t le_rfl
    exact ⟨s, hs.trans ht, rest⟩
  ext := by
    intro c x y l r _ hx r' hr'
    -- An extension in the middle ordering is one in the quotient.
    obtain ⟨i, hi⟩ := l.2
    exact ⟨r', le_rfl, (hr'.trans hx).trans l.1, i, fun k hk _ ↦ (hi k hk).mono (hr'.trans hx)⟩
  meet := by
    intro c x y hx hy h
    obtain ⟨t, ht, ty, i, hi⟩ := h c le_rfl hx c le_rfl
    have tx : t ≤ x.toActual := ht.trans hx
    -- Let x and y belong to the quotient, and let x extend y there. Then we have a condition t
    -- which extends x and y in W, and an index i outside of which x extends y uniformly. A common
    -- extension w in the middle ordering is given by the values of t inside of A i and in `base`,
    -- and by the values of x elsewhere.
    let O (k : X) := k ∈ D.A i ∨ k ∈ D.base
    let w : T.toName.TwoStep := (t.1, fun k ↦ if O k then t.2 k else x.toActual.2 k)
    have w₁ {k} (hk : O k) : w.2 k = t.2 k := ite_eq_left hk
    have w₂ {k} (hk : ¬O k) : w.2 k = x.toActual.2 k := ite_eq_right hk
    have wb (k) (hk : k ∈ D.base) : t.2 k = w.2 k := (w₁ (.inr hk)).symm
    have old {z : T.toName.TwoStep} (tz : t ≤ z) {k} (hk : O k) :
        (T.R k).le (T.see k w.1 w.2) (w.2 k) (z.2 k) ∧ (k ∉ D.A i → D.Uniformly k w w z) := by
      by_cases hb : k ∈ D.base
      · have uni : D.Uniformly k w w z := Uniformly.congr (c := t) (x := t) (y := z)
          (D.same k hb (tz.2 k)) rfl wb (wb k hb) rfl
        exact ⟨uni.actual, fun _ ↦ uni⟩
      have ha := hk.resolve_right hb
      refine ⟨?_, fun h ↦ (h ha).elim⟩
      rw [w₁ hk, D.closed i k ha w.1 w.2 t.2 fun j hj ↦ w₁ (.inr hj)]
      exact tz.2 k
    have new {k} (hk : ¬O k) : D.Uniformly k w w x.toActual :=
      Uniformly.congr (c := w) (x := x.toActual) (y := x.toActual) (PosetName.refl _ _ _) rfl
        (fun _ _ ↦ rfl) (w₂ hk).symm rfl
    have below {z : D.MiddleOrder} (tz : t ≤ z.toActual)
        (out : ∀ {k}, ¬O k → D.Uniformly k w w z) : @LE.le D.MiddleOrder _ w z := by
      refine ⟨⟨tz.1, fun k ↦ ?_⟩, i, fun k hk ↦ ?_⟩
      · by_cases h : O k
        · exact (old tz h).1
        exact (out h).actual
      by_cases h : O k
      · exact (old tz h).2 hk
      exact out h
    have tw : t ≤ w := ⟨le_rfl, fun k ↦ by
      by_cases h : O k
      · exact (w₁ h).symm ▸ (T.R k).refl _ _
      exact (w₂ h).symm ▸ tx.2 k⟩
    exact ⟨t, ht, w, below tx new, below ty fun h ↦ (new h).trans
      ((hi _ (fun q ↦ h (.inl q)) fun q ↦ h (.inr q)).congr rfl wb rfl rfl), tw⟩
  closed := by
    intro A _ _ f c fit val dec
    have sδ : #(Idx δ) < succ δ := (mk_ord_toType δ).trans_lt (lt_succ δ)
    have _ : Nonempty (ElementName T.toName.TwoStep (Idx δ)) :=
      ⟨ElementName.const _ D.nonempty.some⟩
    -- We come to the closure. Let f be a sequence of names for conditions, along A, which is
    -- descending in the quotient. The proof has four steps. In the first one we find names for
    -- indices i such that the comparison of two members is uniform outside of A i and `base`. Since
    -- the length of the sequence fits, for every j' the indices for all pairs (j,j') with j < j'
    -- have a common bound n j', which is again given by a name.
    choose kn hkn using fun q : Idx δ × Idx δ ↦ ElementName.choose_below c
      (fun s i ↦ q.1 ≤ q.2 → q.2 ∈ A → ∃ x y, (f q.1).read s x ∧ (f q.2).read s y ∧
        ∀ k ∉ D.A i, k ∉ D.base → D.Uniformly k s y x) (fun s sc ↦ by
      by_cases le : q.1 ≤ q.2 ∧ q.2 ∈ A
      swap
      · exact ⟨s, le_rfl, D.nonempty.some, fun h h' ↦ (le ⟨h, h'⟩).elim⟩
      obtain ⟨s₁, h₁, x, hx⟩ := (f q.1).dense s
      obtain ⟨s₂, h₂, y, hy⟩ := (f q.2).dense s₁
      have hc := (h₂.trans h₁).trans sc
      obtain ⟨s₃, h₃, sy⟩ := val q.2 le.2 s₂ hc y hy
      obtain ⟨s₄, h₄, _, i, hi⟩ :=
        dec q.1 q.2 le.1 le.2 s₂ hc x y ((f _).mono h₂ hx) hy s₃ h₃ sy s₃ le_rfl
      exact ⟨s₄, ((h₄.trans h₃).trans h₂).trans h₁, i, fun _ _ ↦
        ⟨x, y, (f _).mono ((h₄.trans h₃).trans h₂) hx, (f _).mono (h₄.trans h₃) hy, hi⟩⟩)
      fun l h le hj ↦ by
        obtain ⟨x, y, hx, hy, hi⟩ := h le hj
        exact ⟨x, y, (f _).mono l hx, (f _).mono l hy, fun k hk hb ↦ (hi k hk hb).mono l⟩
    choose! n hn using fun j (hj : j ∈ A) ↦ fit j hj fun i ↦ kn (i, j)
    -- In the second step we replace these names by P-names, below some condition r: the members of
    -- the sequence by g j, and the bounds by l j.
    obtain ⟨r₁, h₁, g, hg⟩ := reads (Idx δ) D.MiddleOrder sδ f c
    obtain ⟨r, h₂, l, hl⟩ := reads (Idx δ) (Idx δ) sδ n r₁
    have rc : r ≤ c := h₂.trans h₁
    -- What p ∈ P decides is the true value of f j, at the conditions of W whose coordinate in P is
    -- below p.
    have same {j : Idx δ} {p : P} {t : T.toName.TwoStep} {x y} (tr : t ≤ r) (tp : t.1 ≤ p)
        (hx : (f j).read t x) (hy : (g j).read p y) : x = y :=
      hg j t (tr.trans h₂) _ _ hx ((g j).mono tp hy)
    -- The third step is the construction of the lower bound u. For a pair b = (j,p) let v b be the
    -- second coordinate of the value of g j as decided by p, if there is one. At the step k this
    -- value is requested by the extensions of p if k is outside of A i, where i is the value of l j
    -- as decided by p. There are fewer than κ pairs.
    let v (b : Idx δ × P) : ∀ k, V k := if q : ∃ x, (g b.1).read b.2 x then q.choose.2 else r.2
    have hv {b : Idx δ × P} {x} (q : (g b.1).read b.2 x) : v b = x.2 := by
      have e' : ∃ x, (g b.1).read b.2 x := ⟨x, q⟩
      rw [show v b = e'.choose.2 from dite_eq_left e', (g b.1).unique e'.choose_spec q]
    let Req (k : X) (b : Idx δ × P) (p : P) := p ≤ b.2 ∧ b.1 ∈ A ∧ (∃ x, (g b.1).read b.2 x) ∧
      ∃ i, (l b.1).read b.2 i ∧ k ∉ D.A i
    have fewer : #(Idx δ × P) < κ :=
      prod_small (inf.trans dκ.le) ((mk_ord_toType δ).trans_lt dκ) few
    -- In `base` we take the values of r, and at the other steps we apply `exists_uniform_bound`.
    have point (k : X) : ∃ u, (T.R k).le (T.see k r.1 r.2) u (r.2 k) ∧ (k ∉ D.base →
        ∀ b, ∀ m ≤ (e k).take (T.see k r.1 r.2), Req k b (root k m) →
          ((T.R k).initial (e k)).le m u (v b k)) := by
      by_cases hb : k ∈ D.base
      · exact ⟨r.2 k, (T.R k).refl _ _, fun h ↦ (h hb).elim⟩
      refine (exists_uniform_bound (T.R k) (e k) (root k) (bounds k hb) fewer (fun b ↦ v b k)
        (Req k) (fun _ _ _ l d ↦ ⟨l.trans d.1, d.2⟩) (T.see k r.1 r.2) (r.2 k) ?_ ?_).imp
          fun y hy ↦ ⟨hy.1, fun _ ↦ hy.2⟩
      -- First we have to verify that the requested values are directed in the uniform sense.
      -- Suppose that v b and v b' are requested, and that b belongs to an earlier member of the
      -- sequence than b'. The step k lies outside of A i, where i is the bound which belongs to the
      -- later member. So it also lies outside of the smaller set which belongs to the pair, and
      -- there the later value extends the earlier one uniformly.
      · intro m hm b b' d d'
        have one {b b' : Idx δ × P} (le : b.1 ≤ b'.1) (d : Req k b (root k m))
            (d' : Req k b' (root k m)) : ∃ q ≤ m, Req k b' (root k q) ∧
              ((T.R k).initial (e k)).le q (v b' k) (v b k) := by
          obtain ⟨p₁, _, ⟨x₀, gx⟩, _⟩ := d
          obtain ⟨p₂, hj, ⟨y₀, gy⟩, i', hi', out⟩ := id d'
          rcases le.eq_or_lt with eq | lt
          · refine ⟨m, le_rfl, d', ?_⟩
            obtain ⟨j, p⟩ := b
            obtain ⟨j', p'⟩ := b'
            obtain rfl : j = j' := eq
            rw [hv gy, hv gx, (g j).unique ((g j).mono p₁ gx) ((g j).mono p₂ gy)]
            exact PosetName.refl _ _ _
          obtain ⟨w, hw, q, hq, sm⟩ := (T.uniform e rf).lift hm
          let s : (T.uniform e rf).toName.TwoStep := (w, q)
          have sr := (T.fromUniform e rf).mono (show s ≤ r from ⟨hw, hq⟩)
          obtain ⟨t₁, ht₁, i, hi⟩ := (kn (b.1, b'.1)).dense s
          obtain ⟨t, ht, i₁, hi₁⟩ := (n b'.1).dense t₁
          have hi := (kn _).mono ht hi
          have ts := ht.trans ht₁
          have tr := ts.trans sr
          obtain ⟨x, y, hx, hy, off⟩ := hkn (b.1, b'.1) t (tr.trans rc) i hi le hj
          have tm : (e k).take (T.see k t.1 t.2) ≤ m :=
            ((e k).take.mono (T.mono ts.1 fun i _ ↦ ts.2 i)).trans sm
          have tp : t.1 ≤ root k m := (fac k t.1 t.2).ge.trans ((root k).mono tm)
          refine ⟨_, tm, ⟨((root k).mono tm).trans p₂, d'.2⟩, ?_⟩
          rw [hv gy, hv gx, ← same tr (tp.trans p₁) hx gx, ← same tr (tp.trans p₂) hy gy]
          obtain rfl := hl _ t tr _ _ hi₁ ((l _).mono (tp.trans p₂) hi')
          exact off k (fun q ↦ out (D.mono (hn _ hj t (tr.trans rc) _ lt _ _ hi hi₁).le q)) hb
        rcases le_total b.1 b'.1 with l | l
        · obtain ⟨q, hq, a, a'⟩ := one l d d'
          exact ⟨q, hq, b', a, a', PosetName.refl _ _ _⟩
        obtain ⟨q, hq, a, a'⟩ := one l d' d
        exact ⟨q, hq, b, a, PosetName.refl _ _ _, a'⟩
      -- Secondly, let w be a condition of the k-th partial ordering below which v b is requested,
      -- and let y extend the value of r at k. We have to find a common extension of y and of the
      -- value of v b. We take a condition with the value y at k which lies over w, and extend it to
      -- a condition t' which decides the j-th member of the sequence and which belongs to the
      -- quotient. Then t' extends this member, so that its value at k is as required.
      intro b w hw ⟨p₁, hj, ⟨x₀, gx⟩, _⟩ y hy
      obtain ⟨w', hw', q', hq, le⟩ := T.lift hw
      let q (i : X) : V i := if i < k then q' i else r.2 i
      let s : T.toName.TwoStep := (w', Function.update q k y)
      have s₁ : s.2 k = y := Function.update_self k y q
      have s₂ {i} (hi : i < k) : s.2 i = q' i :=
        (Function.update_of_ne hi.ne y q).trans (ite_eq_left hi)
      have s₃ {i} (hi : k < i) : s.2 i = r.2 i :=
        (Function.update_of_ne hi.ne' y q).trans (ite_eq_right hi.not_gt)
      have sees {i} (hi : i ≤ k) : T.see i s.1 s.2 = T.see i w' q' :=
        T.loc i w' s.2 q' fun a ha ↦ s₂ (ha.trans_le hi)
      have sr : s ≤ r := ⟨hw', fun i ↦ by
        rcases lt_trichotomy i k with hi | rfl | hi
        · rw [sees hi.le, s₂ hi]
          exact hq i
        · rw [sees le_rfl, s₁]
          exact (T.R i).mono le hy
        rw [s₃ hi]
        exact (T.R i).refl _ _⟩
      obtain ⟨t, ht, x, hx⟩ := (f b.1).dense s
      obtain ⟨t', ht', tx⟩ := val b.1 hj t ((ht.trans sr).trans rc) x hx
      have ts := ht'.trans ht
      refine ⟨_, (T.mono ts.1 fun i _ ↦ ts.2 i).trans ((sees le_rfl).le.trans le), t'.2 k,
        s₁ ▸ ts.2 k, ?_⟩
      rw [hv gx, ← same (ht.trans sr) (ht.1.trans ((fac k w' q').ge.trans
        (((root k).mono ((e k).take.mono le)).trans p₁))) hx gx]
      exact tx.2 k
    choose u ur uv using point
    -- In the last step we verify that r with the values u is a lower bound for all members of the
    -- sequence, in the quotient. Given a member x = f j, we find an extension which decides the
    -- index i = l j. Outside of A i and `base` the values of u extend those of x uniformly, by
    -- construction.
    let r₀ : T.toName.TwoStep := (r.1, u)
    have r₀r : r₀ ≤ r := le_of_forall_le le_rfl ur
    refine ⟨r₀, r₀r.trans rc, r₀, le_refl r₀, fun t ht j hj x hx s hs _ s' hs' ↦ ?_⟩
    have ss := ((hs'.trans hs).trans ht).trans r₀r
    obtain ⟨t₁, k₁, vx⟩ := val j hj s' (ss.trans rc) x ((f j).mono (hs'.trans hs) hx)
    obtain ⟨p, hp, x', hx'⟩ := (g j).dense t₁.1
    obtain ⟨p', hp', i, hi⟩ := (l j).dense p
    obtain ⟨t₂, k₂, lp⟩ := T.toName.fst.lift t₁ p' (hp'.trans hp)
    have t₂s := k₂.trans k₁
    have t₂r := t₂s.trans ss
    have gx := (g j).mono hp' hx'
    obtain rfl := same t₂r lp ((f j).mono (t₂s.trans (hs'.trans hs)) hx) gx
    refine ⟨t₂, t₂s, k₂.trans vx, i, fun k hk hb ↦ ?_⟩
    have := uv k hb (j, p') _ ((e k).take.mono (T.mono t₂r.1 fun i _ ↦ t₂r.2 i))
      ⟨(fac k t₂.1 t₂.2).le.trans lp, hj, ⟨x, gx⟩, i, hi, hk⟩
    rwa [hv gx] at this

/-! ### No new sequences of length μ

Let a < μ be a cardinal at which F factors as a <a-closed partial ordering G and one with the a-c.c.
We need a little more: if q ∈ G is fixed, then outside of some A_i and of `base` the values of the
conditions given by (q,l) must not depend on l. Then two such conditions differ only as far as W is
concerned, and Easton's argument shows that the quotient of the middle ordering by W adds no new
sequences of length less than a. If there are such cardinals a cofinally often below μ, then there
are no new sequences of length less than μ, and we have seen above how to pass to length μ.
-/

/-- Say that F factors steadily at the regular cardinal a if and only if below every condition F is
a projection of a product G × L with the following properties. Here G is <a-closed and L has the
a-c.c.; and for every q ∈ G there is an index i such that outside of A i and of `base` the values of
the conditions given by (q,l) do not depend on l. -/
structure FactorsSteadily (a : Cardinal.{u}) : Prop where
  reg : a.IsRegular
  cover : ∀ x : (T.uniform e rf).toName.TwoStep, ∃ (G L : Type u) (_ : Preorder G) (_ : Preorder L)
    (σ : Projection (G × L) (T.uniform e rf).toName.TwoStep) (z : G × L), σ z ≤ x ∧
      IsLtClosed.{u, u} a G ∧ ChainCondition a L ∧
      ∀ q, ∃ i, ∀ k ∉ D.A i, k ∉ D.base → ∀ l l', (σ (q, l)).2 k = (σ (q, l')).2 k

variable {D rf} {a : Cardinal.{u}}

/-- If F factors steadily at a, then the quotient of the middle ordering by W adds no new sequences
of length less than a. -/
theorem FactorsSteadily.addsNoSequences (H : D.FactorsSteadily rf a) :
    AddsNoSequences (D.toActual rf) a := by
  refine addsNoSequences_of_cover _ H.reg fun s ↦ ?_
  obtain ⟨G, L, _, _, σ, z, hz, cl, cc, st⟩ := H.cover s
  refine ⟨G, L, _, _, σ.comp (D.fromUniform rf), z, (D.fromUniform rf).mono hz, cl, cc,
    fun q p p' t ht h ↦ ⟨t, le_rfl, ?_⟩⟩
  -- We verify that two conditions with the same coordinate in G differ only as far as W is
  -- concerned. Outside of some A i and of `base` their values are the same.
  obtain ⟨i, hi⟩ := ht.2
  obtain ⟨j, hj⟩ := st q
  refine ⟨h, max i j, fun k hk ↦ ?_⟩
  by_cases hb : k ∈ D.base
  · exact D.same k hb (h.2 k)
  exact (hi k fun q ↦ hk (D.mono (le_max_left _ _) q)).congr rfl (fun _ _ ↦ rfl) rfl
    (hj k (fun q ↦ hk (D.mono (le_max_right _ _) q)) hb p p')

/-- If F factors steadily at a, then it preserves the regularity of a. -/
theorem FactorsSteadily.safe (H : D.FactorsSteadily rf a) :
    PosetPreservesRegular (T.uniform e rf).toName.TwoStep a :=
  FactorsUpToProjection.preservesRegular (P := PUnit.{u+1}) ⟨H.reg, fun x ↦
    let ⟨G, L, _, _, σ, z, hz, cl, cc, _⟩ := H.cover x
    ⟨G, L, _, _, cl, cc.prod_unit, σ, z, hz⟩⟩

end Division

namespace Division
variable [WellFoundedLT X] {μ : Cardinal.{u}} {e : ∀ k, InitialPart (F' k) (T.F k)}
    (D : T.Division e μ.ord.cof) (rf : ∀ k, (T.R k).CanCorrectNames)

/-- Let μ be infinite and singular. If F factors steadily at cofinally many cardinals below μ, then
the quotient of the middle ordering by W adds no new sequences of length μ. -/
theorem addsNoSequences (inf : ℵ₀ ≤ μ) (sing : μ.ord.cof < μ)
    (steady : ∀ v < μ, ∃ a, v < a ∧ a ≤ μ ∧ D.FactorsSteadily rf a) :
    AddsNoSequences (D.toActual rf) (succ μ) := addsNoSequences_succ inf sing fun J X small ↦
  let ⟨_, va, _, H⟩ := steady _ small
  H.addsNoSequences J X va

omit [WellFoundedLT X] in
/-- Let μ be infinite. There are at most μ of these linked sets, if there are at most μ functions on
each A i. -/
theorem card_pieces_le (inf : ℵ₀ ≤ μ) (each : ∀ i, #(∀ k : D.A i, V k) ≤ μ) : #D.Pieces ≤ μ := by
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ ↦ μ) each).trans ?_
  rw [sum_const', mk_ord_toType]
  exact mul_le_of_le inf (Ordinal.cof_ord_le μ) le_rfl

end Division

end FullSupportIteration

end TreeProperty
