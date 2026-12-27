module

public import NoAronszajn.BooleanExtensions.ProductsOfAmalgams
public import NoAronszajn.TerminalForcing.Conditions

/-!
# How to meet a dense set: candidates

In the next chapter we shall build inverse systems of algebras over the base B of one large length
ξ, as in BooleanExtensions/InverseSystems. We call such a system a run. It begins with an algebra
which extends a given condition. Each step of a run, from an algebra X of the system to the next
algebra Y, is supposed to take care of one dense set D of conditions. This means that Y extends
members of D below densely many of its elements. The inverse limit will then give us a condition
which decides all the dense sets that have been taken care of. In the present chapter we prepare a
single step.

What stands in the way? There are two problems. First, a member p of D has its own length a, which
is much smaller than ξ, and its algebra is only known to be good up to a. If we put it below an
algebra over B, we have to say what happens to the cardinals between a and ξ. Secondly, we do not
know in advance which members of D will be needed. The algebra X from which the step starts is the
result of the earlier steps, and there are far too many possibilities for X.

**The idea.** For the first problem we use the absorbing extensions of BooleanExtensions/Amalgams.
Suppose that p is small, that is, all its data are smaller than a fixed cardinal c < ξ. If B has an
absorbing extension for the length of p, then the algebra of p has an amalgam with this extension
which is good up to ξ, and this amalgam extends p. The members of D which are small and have some
more harmless properties are called candidates. We do not choose between the candidates. The next
algebra Y will be, roughly, the product of all these amalgams.

For the second problem we think of c as the critical point of an elementary embedding, which sends c
to some cardinal r. The candidates at r are then, roughly, all members of D whose data are smaller
than r. Now X itself is a condition, below each of its nonzero elements x; this is
`TerminalForcing.exists_condition_extending` in TerminalForcing/Conditions. As D is dense, some
member of D extends X↾x. But is it small enough? The point is this. We know next to nothing about X,
but we have a bound for its size, and so there are, up to isomorphism, fewer than κ conditions of
the form X↾x. Since κ is inaccessible, there is one cardinal r₀ < κ such that each of them has an
extension in D whose data are smaller than r₀. This cardinal depends on D, c, B and the number of
filters which we allow over B, but not on X. Hence, if the embedding moves c above r₀, then we find
an extension of X↾x among the candidates at r, whatever X and x may be.

There is one more point, because a product of too many algebras would not be centered over B by few
filters. Let H be a set whose size is the number of filters which we allow over B. If #H is a strong
limit cardinal above c, then there are fewer than #H candidates. For a condition is determined by
relations between its labels and the elements of its base.

What is still missing is the step itself, that is, a homomorphism from the product back to X. This
will occupy us in the last three chapters of this part.

## Main definitions

* `TerminalForcing.RunAt`: the cardinals of a run and the base over which it takes place.
* `TerminalForcing.NumericalAssumptions`: what we suppose about the sizes and lengths of the bases.
* `TerminalForcing.IsCandidate`: a candidate.
* `TerminalForcing.RunAt.stage`: the amalgam which belongs to a small condition, as a labelled
  algebra over the base of the run.
* `TerminalForcing.RunAt.productStage`: the product over all candidates.
* `TerminalForcing.TakesCareOf`: an algebra takes care of a given dense set.
* `TerminalForcing.RunAt.HasExtensionsBelow`: all algebras X which may occur in a run have, below
  all their nonzero elements, small extensions in D.

## Main results

* `TerminalForcing.RunAt.exists_first_algebra`: the first algebra of a run.
* `TerminalForcing.RunAt.takesCareOf_product`: the product over the candidates takes care of D.
* `TerminalForcing.RunAt.exists_bound`: for fewer than κ dense sets there is a bound r < κ for the
  extensions of all algebras X.
* `TerminalForcing.RunAt.HasExtensionsBelow.exists_candidate`: at a cardinal above this bound there
  is a candidate which extends X↾x, for every X and every nonzero x in X.
-/

@[expose] public section

open Cardinal Order
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.TerminalForcing
open StageMaps InverseLimits StageSystem

/-! ### The cardinals of a run

A run takes place over the base B at an index i. It begins with a condition of length δ, and it has
δ many steps. There is a cardinal c above δ which becomes singular in the limit; it will be the
critical point of an elementary embedding. To every step belongs a set V a, whose size is the number
of filters over B which are allowed at this step. These sizes lie between c and the length of B. We
collect what has to be known about the base. In particular we need, for every base which is shorter
than c, that B adds no new subsets of its length, and that B has absorbing extensions which begin at
this length. Nothing in this definition refers to conditions or dense sets. It is a statement about
the system of bases, and as such it will be proved for the global iteration.
-/

/-- The data of a run of length δ at the cardinal c. -/
structure RunAt (S : BaseSystem.{u}) (c δ : Cardinal.{u}) where
  /-- The index of the base. -/
  i : S.I
  /-- For every step a set whose size is the size of this step. -/
  V : δ.ord.ToType → Type u
  /-- A set which is at least as large as all of them. -/
  E : Type u
  inaccessible : c.IsInaccessible
  start_lt : δ < c
  lt_length : c < S.length i
  mk_V_le : ∀ a, #(V a) ≤ #E
  grows : Monotone fun a ↦ #(V a)
  lt_mk_V : ∀ a, c < #(V a)
  mk_V_inaccessible : ∀ a, (#(V a)).IsInaccessible
  mk_E_lt : #E < S.length i
  /-- The base preserves the regularity of its length. -/
  preserves_length : CofinalityAtLeast (S.B i) (S.length i) (S.length i)
  /-- In the extension by the base, a set of size at most #E has at most as many subsets as the
  length. -/
  few_subsets : ∀ T : Type u, #T ≤ #E → FewSubsetNames (S.B i) T (S.length i)
  /-- The base at i adds no new subsets of the length of a base which is shorter than c. -/
  reads : ∀ k (h : S.length k < c),
    AddsNoSubsets (S.toLonger (h.trans lt_length).le) (Idx (S.length k))
  /-- The base at i has absorbing extensions, from the length of the shorter base to its own. -/
  absorbing : ∀ k, S.length k < c → ∀ a,
    Nonempty (AbsorbingExtension (S.B i) (S.length k) #(V a) (S.length i))
  /-- What is required of the base in order that the inverse limits which may occur in the run are
  good up to the length of i. -/
  limits : ∀ a, IsSuccLimit a →
    ReadyForLimit (S.B i) (fun b : Set.Iio a ↦ V b.val) c (S.length i)
  /-- The same requirement for the limit of the whole run. -/
  final : ReadyForLimit (S.B i) V c (S.length i)

/-- The assumptions on the system of bases which are of a purely numerical kind: the cardinal κ is
inaccessible, the lengths are regular cardinals below κ, different indices have different lengths,
and all bases have fewer than κ elements. -/
structure NumericalAssumptions (S : BaseSystem.{u}) (κ : Cardinal.{u}) : Prop where
  inaccessible : κ.IsInaccessible
  injective : Function.Injective S.length
  length_lt : ∀ i, S.length i < κ
  regular : ∀ i, (S.length i).IsRegular
  mk_base_lt : ∀ i, #(S.B i) < κ

variable {S : BaseSystem.{u}} {κ c δ r : Cardinal.{u}} {i j : S.I} {N M : Set κ.ord.ToType}

/-- Every extension of a labelled algebra preserves the regularity of δ, if the algebra does so and
if δ is at most its length. -/
theorem Extension.regular {X : LabelledStage N (S.B i)} {Y : LabelledStage M (S.B j)}
    (f : Extension X Y) (inf : ℵ₀ ≤ S.length i) (l : δ ≤ S.length i)
    (h : CofinalityAtLeast X.C δ δ) : CofinalityAtLeast Y.C δ δ :=
  h.map (.of_addsNoSubsets f.reads)
    (inf.trans (le_succ _)) (l.trans (le_succ _)) (lt_succ_iff.mpr l)

namespace RunAt
variable (w : RunAt S c δ)

/-- The cardinal at which the run takes place is less than κ. -/
theorem lt (w : RunAt S c δ) (g : NumericalAssumptions S κ) : c < κ :=
  w.lt_length.trans (g.length_lt _)

/-! ### The amalgam which belongs to a small condition

Let p be a condition which is small for c. By the theorem of BooleanExtensions/Amalgams there is an
algebra D over the base at i which is good up to the length of i, and to which the algebra of p is
mapped by a complete homomorphism. We regard it as a labelled algebra; the labels of p denote the
images of the elements which they denote in the algebra of p. If p has the length δ, then this is
the first algebra of a run.
-/

section
variable (a : δ.ord.ToType) {p : Condition κ S} (h : p.IsSmall c)

/-- The amalgam of the algebra of p with an absorbing extension of the base at i. -/
def amalgam : GoodAmalgam p.alg.K (S.toLonger (h.length_lt.trans w.lt_length).le) p.length
    #(w.V a) (S.length w.i) :=
  have l := (w.lt_mk_V a).le
  ((w.absorbing p.i h.length_lt a).some.exists_goodAmalgam p.spec.1.isAdmissible
    (S.toLonger_injective _) (w.reads _ h.length_lt) (h.length_lt.le.trans l)
      ((p.mk_algebra_le.trans h.mk_dom_lt.le).trans l)).some

/-- The condition p with its amalgam, as a factor of a product. -/
def arm : Arm (S.B w.i) where
  V := S.B p.i
  Q := p.alg.C
  D := (w.amalgam a h).D
  β := S.toLonger (h.length_lt.trans w.lt_length).le
  L := (w.amalgam a h).L
  J := (w.amalgam a h).J
  length := p.length

/-- This factor is small, for c and for the size of V a. -/
theorem arm_isSmall : (w.arm a h).IsSmall c #(w.V a) :=
  ⟨p.aleph0_lt_length.le, h.length_lt, h.mk_base_lt, p.mk_algebra_le.trans_lt h.mk_dom_lt,
    (w.amalgam a h).dense⟩

/-- The amalgam as a labelled algebra over the base at i. -/
def stage : LabelledStage (labelsBelow κ c) (S.B w.i) where
  C := (w.arm a h).D
  K := (w.arm a h).L
  tag s := if m : s.val ∈ p.dom then (w.arm a h).J (p.alg.tag ⟨s, m⟩) else ⊥

/-- A label of p denotes the image of the element which it denotes in the algebra of p. -/
theorem stage_tag {s : labelsBelow κ c} (m : s.val ∈ p.dom) :
    (w.stage a h).tag s = (w.amalgam a h).J (p.alg.tag ⟨s, m⟩) := dite_eq_left m

/-- The amalgam extends p. -/
def stageExtension : Extension p.alg (w.stage a h) where
  length_le := (h.length_lt.trans w.lt_length).le
  hom := (w.amalgam a h).J
  reads := (w.amalgam a h).reads
  map_tag s := ⟨h.lt_of_mem s s.2, (w.stage_tag a h (s := ⟨s, h.lt_of_mem s s.2⟩) s.2).symm⟩
  map_base b := ((w.amalgam a h).commute b).symm

/-- If the algebra of p preserves the regularity of δ ≤ `p.length`, then the amalgam is as required
of an algebra in a run. -/
theorem stage_isStageFor (l : δ ≤ p.length) (k : CofinalityAtLeast p.alg.C δ δ) :
    IsStageFor (w.V a) δ (S.length w.i) (w.stage a h).toStage where
  few := let ⟨I, _, e, d⟩ := (w.amalgam a h).dense; ⟨I, .ofDenseSubset _ _ d, e, rfl⟩
  good := (w.amalgam a h).isGoodUpTo
  regular := (w.stageExtension a h).regular p.aleph0_lt_length.le l k
  nontrivial := (w.amalgam a h).injective.nontrivial

/-- If the length of p is δ, then the amalgam may stand at the beginning of the run. -/
theorem exists_first_algebra (h : p.IsSmall c) (e : p.length = δ) :
    ∃ X : LabelledStage (labelsBelow κ c) (S.B w.i),
      IsStageFor (w.V a) δ (S.length w.i) X.toStage ∧ Nonempty (Extension p.alg X) :=
  ⟨_, w.stage_isStageFor a h e.ge (e ▸ p.spec.1.isAdmissible.preserves_length),
    ⟨w.stageExtension a h⟩⟩

end

end RunAt

/-! ### Candidates

We come to the central notion of the chapter. A candidate for D is a member p of D which is small
for c, whose length is at least δ, and whose algebra preserves the regularity of δ. If τ is a strong
limit cardinal above c, then there are fewer than τ candidates.
-/

/-- Say that p is a candidate for the set D if and only if p is a member of D which is small for c,
with a length of at least δ, and the algebra of p preserves the regularity of δ. -/
structure IsCandidate (D : Set (Condition κ S)) (c δ : Cardinal.{u}) (p : Condition κ S) :
    Prop where
  mem : p ∈ D
  isSmall : p.IsSmall c
  le_length : δ ≤ p.length
  regular : CofinalityAtLeast p.alg.C δ δ

/-- The set of all candidates for D. -/
abbrev Candidate (D : Set (Condition κ S)) (c δ : Cardinal.{u}) := {p // IsCandidate D c δ p}

/-- If τ is a strong limit cardinal above c, then there are fewer than τ candidates. -/
theorem mk_candidate_lt (g : NumericalAssumptions S κ) (D : Set (Condition κ S)) {τ : Cardinal.{u}}
    (l : c ≤ κ) (t : τ.IsStrongLimit) (u : c < τ) : #(Candidate D c δ) < τ :=
  (mk_le_of_injective (f := fun p : Candidate D c δ ↦
    (⟨p.1, p.2.isSmall⟩ : {p : Condition κ S // p.IsSmall c})) fun _ _ e ↦
      Subtype.ext (congrArg (fun x ↦ x.val) e)).trans_lt (mk_conditions_lt g.injective l t u)

/-! ### Algebras which take care of a dense set

What do we want from the next algebra Y of a run? It should extend members of D, and a single
element of Y below which this is true does not suffice, since a thread in which we are interested
may be 0 there. So we ask that the elements below which Y extends a member of D have the join 1.
Then every nonzero element of Y meets one of them, and this is all we shall need in the limit.

The product over all candidates has this property. For each coordinate z let u be the element of the
product which is 1 at z and 0 elsewhere. These elements have the join 1, and below u the product
extends the candidate at z.
-/

/-- Say that Y takes care of D if and only if 1 is the join of all u such that Y↾u extends some
condition in D which is small for c. -/
def TakesCareOf (c : Cardinal.{u}) (D : Set (Condition κ S)) (Y : LabelledStage N (S.B i)) :=
  (⨆ u : {u : Y.C // ∃ d ∈ D, d.IsSmall c ∧ Nonempty (Extension d.alg (below Y u))}, u.val) = ⊤

namespace RunAt
variable (w : RunAt S c δ) (a : δ.ord.ToType) (D : Set (Condition κ S))

/-- The candidates for D with their amalgams. -/
def arms (p : Candidate D c δ) : Arm (S.B w.i) := w.arm a p.2.isSmall

variable {D} in
/-- These factors are small, for c and for the size of V a. -/
theorem arms_isSmall (p : Candidate D c δ) : (w.arms a D p).IsSmall c #(w.V a) :=
  w.arm_isSmall a p.2.isSmall

/-- The product over all candidates has at most #(V a) coordinates. -/
theorem card_coordinate_le (g : NumericalAssumptions S κ) :
    #(Arm.Coordinate (w.arms a D) (w.V a)) ≤ #(w.V a) :=
  Arm.card_coordinate_le w.inaccessible.isStrongLimit (w.lt_mk_V a).le (w.mk_V_inaccessible a)
    (mk_candidate_lt g D (w.lt g).le (w.mk_V_inaccessible a).isStrongLimit (w.lt_mk_V a)).le
      (w.arms_isSmall a)

/-- The product over all candidates, as a labelled algebra over the base at i. At each coordinate a
label denotes what it denotes in the candidate. -/
def productStage : LabelledStage (labelsBelow κ c) (S.B w.i) where
  C := Arm.Product (w.arms a D) (w.V a)
  K := Arm.base (w.arms a D) (w.V a)
  tag s z := (w.stage a z.1.2.isSmall).tag s

/-- The product over the candidates takes care of D. -/
theorem takesCareOf_product : TakesCareOf c D (w.productStage a D) := by
  let unit (z : Arm.Coordinate (w.arms a D) (w.V a)) : (w.productStage a D).C :=
    Function.update ⊥ z ⊤
  refine top_unique fun z ↦ ?_
  -- We claim that the algebra below the unit at z extends the candidate at z. It is isomorphic to
  -- the factor at z.
  suffices h : Nonempty (Extension z.1.1.alg (below (w.productStage a D) (unit z))) by
    have l := le_iSup (fun u : {u : (w.productStage a D).C // ∃ d ∈ D, d.IsSmall c ∧
      Nonempty (Extension d.alg (below (w.productStage a D) u))} ↦ u.val)
        ⟨unit z, _, z.1.2.mem, z.1.2.isSmall, h⟩ z
    exact (Function.update_self (β := fun z ↦ (w.arms a D z.1).D) z ⊤ ⊥).ge.trans l
  have top : unit z z = ⊤ := Function.update_self ..
  let e : ↥(Set.Iic (unit z)) ≃o (w.arm a z.1.2.isSmall).D := {
    toFun x := x.val z
    invFun y := ⟨Function.update ⊥ z y, update_le_update_iff.mpr ⟨le_top, fun _ _ ↦ le_rfl⟩⟩
    left_inv x := Subtype.ext (funext fun k ↦ by
      by_cases h : k = z
      · subst k; exact Function.update_self ..
      refine (Function.update_of_ne h ..).trans (bot_unique ((x.2 k).trans_eq ?_)).symm
      exact Function.update_of_ne h ..)
    right_inv y := Function.update_self ..
    map_rel_iff' := fun {x y} ↦ ⟨fun h k ↦ by
      by_cases l : k = z
      · subst k; exact h
      exact ((x.2 k).trans_eq (Function.update_of_ne l ..)).trans bot_le, fun h ↦ h z⟩ }
  let f := w.stageExtension a z.1.2.isSmall
  have eq (x : (w.productStage a D).C) : e (BV.ConeAlgebra.restrict (unit z) x) = x z :=
    (congrArg (· ⊓ x z) top).trans (top_inf_eq _)
  exact ⟨{
    length_le := f.length_le
    hom := e.symm.toCompleteLatticeHom.comp f.hom
    reads := (addsNoSubsets_of_surjective e.symm.surjective).comp f.reads
    map_tag := fun s ↦ (f.map_tag s).imp fun h t ↦ e.symm_apply_eq.mpr
      (t.trans (eq ((w.productStage a D).tag ⟨s, h⟩)).symm)
    map_base := fun b ↦ e.symm_apply_eq.mpr
      ((f.map_base b).trans (eq ((w.productStage a D).K _)).symm) }⟩

/-! ### One bound for all algebras X

Consider the algebras X which might occur in a run at the step a. Such an algebra is centered over
the base by at most #(V a) filters, so we have a bound for its size. Hence all these algebras, below
all their nonzero elements, are conditions which are small for one cardinal b < κ. There are fewer
than κ such conditions, and we choose for each of them an extension in D. Since κ is regular, one
cardinal r < κ bounds the data of all these extensions. This is the place where we use that an
algebra under construction is itself a condition. The reader should note that r does not depend on
X; it cannot, for X is not yet known when r is chosen.
-/

/-- Say that r is a bound for D at the step a if and only if the following holds. Let X be an
algebra over the base at i, with labels below c, which might occur in a run at the step a. Then for
every nonzero x in X there is a condition in D which extends X↾x and which is small for r. -/
def HasExtensionsBelow (r : Cardinal.{u}) : Prop :=
  ∀ X : LabelledStage (labelsBelow κ c) (S.B w.i), IsStageFor (w.V a) δ (S.length w.i) X.toStage →
    ∀ x : X.C, x ≠ ⊥ → ∃ p ∈ D, p.IsSmall r ∧ Nonempty (Extension (below X x) p.alg)

/-- An algebra which might occur in a run, or as its limit, is admissible. -/
theorem isAdmissible {H : Type u} (l : #H ≤ #w.E) {X : Stage (S.B w.i)}
    (h : IsStageFor H δ (S.length w.i) X) : IsAdmissible (S.length w.i) X.K := by
  obtain ⟨T, F, k, e⟩ := h.few
  exact e ▸ .of_centering F (w.inaccessible.aleph0_lt.trans w.lt_length) h.good
    ((k.trans l).trans_lt w.mk_E_lt) w.preserves_length (w.few_subsets T (k.trans l))

variable {w a D}

variable (w) in
/-- Let κ and the system satisfy the numerical assumptions. For δ dense sets Δ a there is some r < κ
which is a bound for Δ a at the step a, for all a. -/
theorem exists_bound (g : NumericalAssumptions S κ) {Δ : δ.ord.ToType → Set (Condition κ S)}
    (dense : ∀ a p, ∃ q ≤ p, q ∈ Δ a) : ∃ r < κ, ∀ a, w.HasExtensionsBelow a (Δ a) r := by
  have lim := g.inaccessible.isStrongLimit
  -- An algebra which is centered over the base by at most #E filters has at most d elements.
  let d := (2 : Cardinal.{u}) ^ (#(S.B w.i) * #w.E)
  have small : d < κ := lim.isStrongPrelimit (mul_lt_of_lt g.inaccessible.aleph0_lt.le
    (g.mk_base_lt _) (w.mk_E_lt.trans (g.length_lt _)))
  let b := succ (max (S.length w.i) (max d #(S.B w.i)))
  have below : b < κ := lim.isSuccLimit.succ_lt
    (max_lt (g.length_lt _) (max_lt small (g.mk_base_lt _)))
  have bounds : max (S.length w.i) (max d #(S.B w.i)) < b := lt_succ _
  simp only [max_lt_iff] at bounds
  -- We choose the extensions of all conditions which are small for b, and a bound for them.
  choose q le mem using fun x : {p : Condition κ S // p.IsSmall b} × δ.ord.ToType ↦
    dense x.2 x.1.1
  choose v hv sm using fun x ↦ (q x).exists_isSmall g.inaccessible g.mk_base_lt
  have few : #({p : Condition κ S // p.IsSmall b} × δ.ord.ToType) < κ := by
    rw [mk_prod, lift_id, lift_id, mk_ord_toType]
    exact mul_lt_of_lt g.inaccessible.aleph0_lt.le (mk_conditions_lt g.injective below.le lim below)
      (w.start_lt.trans (w.lt g))
  refine ⟨⨆ x, v x, iSup_lt_of_lt_cof_ord (few.trans_eq g.inaccessible.isRegular.cof_ord.symm) hv,
    fun a X h x n ↦ ?_⟩
  -- Now let X be such an algebra. We regard X↾x as a condition p. Then p is small for b.
  have size : #X.C < b := by
    obtain ⟨T, F, l, _⟩ := h.few
    exact (F.card.trans (power_le_power_left two_ne_zero
      (mul_le_mul_right (l.trans (w.mk_V_le a)) _))).trans_lt bounds.2.1
  have mk := mk_labelsBelow (κ := κ) below.le
  have cb : c < b := w.lt_length.trans bounds.1
  obtain ⟨p, dom, few, len, f, -⟩ := exists_condition_extending (M := labelsBelow κ b)
    (fun s h ↦ LT.lt.trans h (ord_lt_ord.mpr cb))
    ((w.inaccessible.aleph0_lt.trans cb).le.trans_eq mk.symm)
    (((mk_labelsBelow (w.lt g).le).trans_lt cb).trans_eq mk.symm) (size.trans_eq mk.symm)
    (mk.trans_le below.le) (g.length_lt _) (w.isAdmissible (w.mk_V_le a) h) n
  have hp : p.IsSmall b :=
    ⟨len.trans_lt bounds.1, g.injective len ▸ bounds.2.2, few.trans_eq mk, dom⟩
  let x' : {p : Condition κ S // p.IsSmall b} × δ.ord.ToType := (⟨p, hp⟩, a)
  exact ⟨q x', mem x', (sm x').mono (le_ciSup Cardinal.bddAbove_of_small x'),
    ⟨(le x').some.comp f⟩⟩

/-- Let r be a bound for D at the step a, and let X be an algebra which might occur in a run at this
step. Then for every nonzero x in X some candidate for D at r extends X↾x. -/
theorem HasExtensionsBelow.exists_candidate (h : w.HasExtensionsBelow a D r)
    {X : LabelledStage (labelsBelow κ c) (S.B w.i)}
    (hX : IsStageFor (w.V a) δ (S.length w.i) X.toStage) {x : X.C} (n : x ≠ ⊥) :
    ∃ q : Candidate D r δ, Nonempty (Extension (below X x) q.1.alg) := by
  obtain ⟨q, m, l, ⟨f⟩⟩ := h X hX x n
  have d := (w.start_lt.trans w.lt_length).le
  exact ⟨⟨q, m, l, d.trans f.length_le, (f.comp (.toBelow x)).regular
    (w.inaccessible.aleph0_lt.trans w.lt_length).le d hX.regular⟩, ⟨f⟩⟩

/-- A cardinal above a bound is also a bound. -/
theorem HasExtensionsBelow.mono (h : w.HasExtensionsBelow a D r) {t : Cardinal.{u}} (l : r ≤ t) :
    w.HasExtensionsBelow a D t := fun X hX x n ↦
  let ⟨q, m, k, f⟩ := h X hX x n; ⟨q, m, k.mono l, f⟩

end RunAt

end TreeProperty.TerminalForcing
