module

public import NoAronszajn.BooleanExtensions.Amalgams
public import NoAronszajn.BooleanExtensions.ConstructionOfSystems

/-!
# The terminal forcing: small algebras which are good up to their length

We want two things from the last forcing of the proof. In the extension the tree property should
hold at every regular cardinal strictly between ω₁ and κ, where κ is the Vopěnka cardinal of the
main theorem. And κ itself should stay inaccessible, so that the sets of rank less than κ form a
model of ZFC. Either of these is easy to arrange if we give up the other: a forcing which makes
every ordinal below κ countable leaves no cardinals about which anything would have to be proved.
The difficulty is to have both, for a forcing which treats κ many cardinals one after the other has
every opportunity to collapse κ.

**The idea.** We do not treat the cardinals one after the other. Instead, a condition is itself a
small forcing which has already done part of the work. It is a pair (E,a), where E is a complete
Boolean algebra with fewer than κ elements and a < κ is a cardinal, which we call the length of the
condition. The algebra E is good up to a. Recall what this means. Let d ≤ a be a regular cardinal of
the ground model. Then below densely many elements of E one of three things is true: d is at most ω₁
in the extension, and nothing is claimed about it; or d is given a cofinal sequence of smaller
length; or d becomes the successor of a cardinal, and every tree of height d whose levels have size
less than d has a cofinal branch. A condition (E',a') extends (E,a) if a ≤ a' and if there is a
complete homomorphism from E to E' such that every subset of a in V^{E'} belongs already to V^E. So
E' may be a much larger algebra than E, but it is not allowed to disturb what has been achieved:
whatever E decides about trees of height at most a is decided once and for all.

The homomorphism from E to E' need not be injective. In particular we may pass from E to the algebra
E↾x of all y ≤ x, for a nonzero x in E. This extension decides that x belongs to the generic filter.
Thus a generic filter for the terminal forcing provides a generic filter for the algebra of each
condition which belongs to it, and at the same time it chooses larger and larger algebras.

Why should κ stay regular? This is the heart of the matter, and it is here that the large cardinal
is used. We have to show that fewer than κ dense sets can be decided inside the algebra of a single
condition. Such an algebra will be obtained as the inverse limit of a system of algebras, in which
each step takes care of one of the dense sets. Three observations make the construction possible.
First, every algebra which occurs in the system is itself a condition, below each of its nonzero
elements. So a dense set has a member which extends it, and we do not have to foresee what this
member looks like. Secondly, a step of the system is a normal measure whose values belong to the
algebra which has been constructed so far. It comes from an elementary embedding, and only local
information about this algebra is needed in order to define it. Thirdly, the embedding is chosen
last. The dense sets are given first. The algebras which depend on them are defined for all possible
critical points at the same time, and only then do we ask Vopěnka's principle for an embedding which
respects these algebras.

Two further ingredients make the definition of a condition look more complicated than this. The
algebra E lies over a base algebra, which depends only on the length a; in the application the bases
are the completions of the initial segments of one long iteration. The bases take care of the large
cardinals: if E is centered over its base by few filters, then the tree property at larger cardinals
passes from the extension by the base to the extension by E. Moreover, the elements of E are
labelled by ordinals below κ, and an extension has to respect the labels. The advantage of the
labels is that there is at most one homomorphism which witnesses that one condition extends another.
And since a condition is determined by its length and by relations between its labels and the
elements of its base, there are only κ many conditions, and fewer than κ conditions with given
bounds for their data.

We remind the reader that no generic filter occurs in the Lean text. Statements about V^E are
statements about Boolean values, as was explained in Forcing/ChainConditions.

In this chapter we define the forcing, and we construct the canonical complete homomorphism from the
algebra of a condition to the completion of the terminal forcing below this condition. The theorem
`TerminalForcing.exists_condition_extending` is the first of the three observations. It tells us
that density arguments apply to algebras which are still under construction. Finally we count the
conditions.

## Main definitions

* `TerminalForcing.BaseSystem`: the bases, with complete embeddings from the shorter to the longer
  ones.
* `TerminalForcing.Extension`: a labelled algebra over a base extends another one.
* `TerminalForcing.below`: the relative algebra X↾x.
* `TerminalForcing.Condition`: the terminal forcing over a system of bases.
* `TerminalForcing.Condition.IsSmall`: all data of a condition are smaller than a given cardinal.

## Main results

* `TerminalForcing.Condition.toCompletion`: the complete homomorphism from the algebra of a
  condition p to the completion of the terminal forcing below p.
* `TerminalForcing.exists_condition_extending`: every small admissible algebra over a base whose
  length is less than κ is a condition, below each of its nonzero elements.
* `TerminalForcing.mk_conditions_lt`: there are few conditions with given bounds for their data.
-/

@[expose] public section

open Cardinal Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.TerminalForcing
open StageMaps StageSystem
open scoped BV.ConeAlgebra

/-! ### Algebras over a system of bases

To each length belongs a base algebra, and there are embeddings from the shorter to the longer
bases. We consider algebras X over a base some of whose elements are labelled by ordinals below κ.
In Lean this is a `LabelledStage N (S.B i)`, where i is the index of the base and N is the set of
the labels. We define when such an algebra Y extends another algebra X: the labels of X are labels
of Y, and there is a complete homomorphism from X to Y which adds no new subsets of the length of X
and respects the labels and the bases.
-/

/-- A system of bases: complete Boolean algebras B i, each with a cardinal as its length, and
complete embeddings from the shorter to the longer ones. -/
structure BaseSystem where
  I : Type u
  length : I → Cardinal.{u}
  B : I → Type u
  [alg : ∀ i, CompleteBooleanAlgebra (B i)]
  /-- The embedding of a base in one which is at least as long. It depends only on the two indices.
  -/
  toLonger : ∀ {i j}, length i ≤ length j → CompleteLatticeHom (B i) (B j)
  toLonger_refl : ∀ i (x : B i), toLonger le_rfl x = x
  toLonger_comp : ∀ {i j k} (e : length i ≤ length j) (f : length j ≤ length k) (x : B i),
    toLonger f (toLonger e x) = toLonger (e.trans f) x
  toLonger_injective : ∀ {i j} (e : length i ≤ length j), Function.Injective (toLonger e)

attribute [instance] BaseSystem.alg

variable {S : BaseSystem.{u}} {κ c : Cardinal.{u}} {i j k : S.I} {N M O : Set κ.ord.ToType}

/-- An extension Y of the labelled algebra X, where X is an algebra over the base at i and Y is an
algebra over the base at j. -/
structure Extension (X : LabelledStage N (S.B i)) (Y : LabelledStage M (S.B j)) where
  length_le : S.length i ≤ S.length j
  /-- The homomorphism from X to Y. It need not be injective. -/
  hom : CompleteLatticeHom X.C Y.C
  /-- It adds no new subsets of the length of i. -/
  reads : AddsNoSubsets hom (Idx (S.length i))
  /-- It respects the labels. -/
  map_tag : ∀ s : N, ∃ h : s.val ∈ M, hom (X.tag s) = Y.tag ⟨s, h⟩
  /-- It commutes with the homomorphisms from the bases. -/
  map_base : ∀ b, hom (X.K b) = Y.K (S.toLonger length_le b)

/-- The relative algebra X↾x, as an algebra over the same base and with the same labels. -/
def below (X : LabelledStage N (S.B i)) (x : X.C) : LabelledStage N (S.B i) where
  C := ↥(Set.Iic x)
  K := (BV.ConeAlgebra.restrict x).comp X.K
  tag s := BV.ConeAlgebra.restrict x (X.tag s)

namespace Extension
variable {X : LabelledStage N (S.B i)} {Y : LabelledStage M (S.B j)} {Z : LabelledStage O (S.B k)}

/-- If Y extends X and Z extends Y, then Z extends X. -/
def comp (g : Extension Y Z) (f : Extension X Y) : Extension X Z where
  length_le := f.length_le.trans g.length_le
  hom := g.hom.comp f.hom
  reads := (g.reads.of_card_le ((mk_ord_toType _).trans_le f.length_le)).comp f.reads
  map_tag s := by
    obtain ⟨h, e⟩ := f.map_tag s
    obtain ⟨h', e'⟩ := g.map_tag ⟨s, h⟩
    exact ⟨h', (congrArg g.hom e).trans e'⟩
  map_base b := (congrArg g.hom (f.map_base b)).trans
    ((g.map_base _).trans (congrArg Z.K (S.toLonger_comp _ _ b)))

/-- An algebra Y over the same base extends X if there is a surjective homomorphism from X to Y
which respects the labels and the base. -/
def ofSurjective {Y : LabelledStage M (S.B i)} (f : CompleteLatticeHom X.C Y.C)
    (s : Function.Surjective f) (tag : ∀ s : N, ∃ h : s.val ∈ M, f (X.tag s) = Y.tag ⟨s, h⟩)
    (base : ∀ b, f (X.K b) = Y.K b) : Extension X Y where
  length_le := le_rfl
  hom := f
  reads := addsNoSubsets_of_surjective s
  map_tag := tag
  map_base b := (base b).trans (congrArg Y.K (S.toLonger_refl i b).symm)

/-- The relative algebra X↾x extends X. -/
def toBelow (x : X.C) : Extension X (below X x) :=
  ofSurjective (BV.ConeAlgebra.restrict x) (BV.ConeAlgebra.onto x) (fun s ↦ ⟨s.2, rfl⟩) fun _ ↦ rfl

/-- If Y extends X, and x is sent to 1 in Y, then Y extends X↾x. -/
def ofBelow (f : Extension X Y) {x : X.C} (h : f.hom x = ⊤) : Extension (below X x) Y :=
  let U : CompleteLatticeHom ↥(Set.Iic x) Y.C :=
    OrderIso.IicTop.toCompleteLatticeHom.comp (ConeHom.restrictHom f.hom h.ge)
  have act (y : X.C) : U (BV.ConeAlgebra.restrict x y) = f.hom y := by
    change ⊤ ⊓ f.hom (x ⊓ y) = _
    rw [map_inf, h, top_inf_eq, top_inf_eq]
  have e : f.hom = U.comp (BV.ConeAlgebra.restrict x) := CompleteLatticeHom.ext fun y ↦ (act y).symm
  { length_le := f.length_le
    hom := U
    reads := (e ▸ f.reads).of_comp
    map_tag := fun s ↦ (f.map_tag s).imp fun _ z ↦ (act _).trans z
    map_base := fun b ↦ (act _).trans (f.map_base b) }

/-- The homomorphism to X↾x sends x to 1. -/
theorem toBelow_eq_top (x : X.C) : (toBelow x).hom x = ⊤ := BV.ConeAlgebra.full_iff.mpr le_rfl

/-- If all elements of X are labelled, then there is only one homomorphism to a given extension. -/
theorem hom_unique (s : Function.Surjective X.tag) (f g : Extension X Y) : f.hom = g.hom := by
  refine CompleteLatticeHom.ext fun x ↦ ?_
  obtain ⟨s, rfl⟩ := s x
  obtain ⟨_, e⟩ := f.map_tag s
  obtain ⟨_, e'⟩ := g.map_tag s
  exact e.trans e'.symm

end Extension

/-! ### Conditions

A condition is a non-trivial labelled algebra E over a base, such that every element of E has a
label, there are fewer than κ labels, the length of the base is less than κ, and E is admissible for
this length. We do not take the algebra itself as a part of the condition, for then there would be
too many conditions. Instead a condition consists of the index of the base, the set of its labels,
the ordering which E induces on them, and the relation which says that a label denotes the image of
a given element of the base. These data determine E up to a unique isomorphism. This is a technical
point, and the reader may think of the algebra E with its labels.
-/

/-- What is required of a labelled algebra over the base at i in order to be the algebra of a
condition. -/
structure IsConditionAlgebra (X : LabelledStage N (S.B i)) : Prop where
  nontrivial : Nontrivial X.C
  /-- Every element has a label. -/
  exists_tag : Function.Surjective X.tag
  isAdmissible : IsAdmissible (S.length i) X.K

/-- A condition of the terminal forcing over the system S. -/
structure Condition (κ : Cardinal.{u}) (S : BaseSystem.{u}) where
  /-- The index of the base. -/
  i : S.I
  /-- The set of the labels. -/
  dom : Set κ.ord.ToType
  /-- The ordering of the labels. -/
  le' : dom → dom → Prop
  /-- The label s denotes the image of the element b of the base. -/
  denotes : S.B i → dom → Prop
  length_lt : S.length i < κ
  mk_dom_lt : #dom < κ
  exists_algebra : ∃ X : LabelledStage dom (S.B i), IsConditionAlgebra X ∧
    (∀ s t, le' s t ↔ X.tag s ≤ X.tag t) ∧ ∀ b s, denotes b s ↔ X.K b = X.tag s

namespace Condition
variable {p q r t : Condition κ S}

/-- The algebra of a condition, with its homomorphism from the base and its labels. We choose one of
the algebras with the given data. -/
def alg (p : Condition κ S) : LabelledStage p.dom (S.B p.i) := p.exists_algebra.choose

/-- The algebra has the required properties, and it induces the ordering of the labels and the
relation between the base and the labels. -/
theorem spec (p : Condition κ S) : IsConditionAlgebra p.alg ∧
    (∀ s t, p.le' s t ↔ p.alg.tag s ≤ p.alg.tag t) ∧
      ∀ b s, p.denotes b s ↔ p.alg.K b = p.alg.tag s :=
  p.exists_algebra.choose_spec

/-- The length of a condition. -/
abbrev length (p : Condition κ S) := S.length p.i

/-- The algebra of a condition is not trivial. -/
instance (p : Condition κ S) : Nontrivial p.alg.C := p.spec.1.nontrivial

/-- The length of a condition is uncountable. -/
theorem aleph0_lt_length (p : Condition κ S) : ℵ₀ < p.length := p.spec.1.isAdmissible.aleph0_lt

/-- The algebra of a condition has at most as many elements as there are labels. -/
theorem mk_algebra_le (p : Condition κ S) : #p.alg.C ≤ #p.dom :=
  mk_le_of_surjective p.spec.1.exists_tag

/-- So it has fewer than κ elements. -/
theorem mk_algebra_lt (p : Condition κ S) : #p.alg.C < κ := p.mk_algebra_le.trans_lt p.mk_dom_lt

/-- A condition q extends p if and only if its algebra extends the algebra of p. -/
instance : Preorder (Condition κ S) where
  le q p := Nonempty (Extension p.alg q.alg)
  le_refl p := ⟨.ofSurjective (.id _) Function.surjective_id (fun s ↦ ⟨s.2, rfl⟩) fun _ ↦ rfl⟩
  le_trans _ _ _ := fun ⟨g⟩ ⟨f⟩ ↦ ⟨g.comp f⟩

/-- The homomorphism from the algebra of p to the algebra of an extension r of p. -/
def hom (h : r ≤ p) : CompleteLatticeHom p.alg.C r.alg.C := h.some.hom

/-- As the labels cover the algebra of p, there is only one such homomorphism. -/
theorem hom_eq (h : r ≤ p) (f : Extension p.alg r.alg) : f.hom = hom h :=
  f.hom_unique p.spec.1.exists_tag _

/-- These homomorphisms commute with each other. -/
theorem hom_comp (h : r ≤ p) (k : t ≤ r) (x : p.alg.C) : hom (k.trans h) x = hom k (hom h x) :=
  congrArg (fun f : CompleteLatticeHom _ _ ↦ f x) (hom_eq (k.trans h) (k.some.comp h.some)).symm

/-- Let X be a labelled algebra as it is required for a condition, with fewer than κ labels, over a
base of length less than κ. Then X is the algebra of a condition, up to an isomorphism. -/
theorem exists_of_algebra {X : LabelledStage N (S.B i)} (h : IsConditionAlgebra X)
    (low : S.length i < κ) (few : #N < κ) : ∃ p : Condition κ S, p.dom = N ∧ p.length = S.length i ∧
      Nonempty (Extension p.alg X) ∧ ∃ f : Extension X p.alg, Function.Bijective f.hom := by
  let p : Condition κ S := ⟨i, N, fun s t ↦ X.tag s ≤ X.tag t, fun b s ↦ X.K b = X.tag s, low, few,
    X, h, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨z, le, base⟩ := p.spec
  -- Let u x be a label of x. The two algebras induce the same ordering on the labels, and so we
  -- obtain an isomorphism e if we send x to the element of the other algebra with the label u x.
  choose u hu using h.exists_tag
  let f : X.C ↪o p.alg.C := OrderEmbedding.ofMapLEIff (fun x ↦ p.alg.tag (u x)) fun x y ↦
    (le _ _).symm.trans (show X.tag (u x) ≤ X.tag (u y) ↔ _ by rw [hu, hu])
  have tag (s : N) : f (X.tag s) = p.alg.tag s :=
    le_antisymm ((le _ s).mp (hu _).le) ((le s _).mp (hu _).ge)
  let e : X.C ≃o p.alg.C := RelIso.ofSurjective f fun x ↦
    let ⟨s, hs⟩ := z.exists_tag x; ⟨X.tag s, (tag s).trans hs⟩
  have base' (b) : e (X.K b) = p.alg.K b := (base b _).mp (hu _).symm |>.symm
  exact ⟨p, rfl, rfl, ⟨.ofSurjective e.symm.toCompleteLatticeHom e.symm.surjective
    (fun s ↦ ⟨s.2, e.symm_apply_eq.mpr (tag s).symm⟩) fun b ↦ e.symm_apply_eq.mpr (base' b).symm⟩,
    .ofSurjective e.toCompleteLatticeHom e.surjective (fun s ↦ ⟨s.2, tag s⟩) base', e.bijective⟩

end Condition

/-! ### Algebras under construction are conditions

This is the place where the forcing supports its own construction. Let X be a small admissible
algebra over a base. It may be the result of a long construction, and we may know very little about
it. Nevertheless X↾x is, for every nonzero x in X, the algebra of a condition. So every dense set of
conditions has a member which extends X↾x. We only have to find labels for all elements of X. We
take them from a set M of labels which is larger than X and larger than the set N of the labels
already in use.
-/

/-- If X is admissible, then so is X↾x. -/
theorem _root_.TreeProperty.IsAdmissible.below {X : LabelledStage N (S.B i)}
    (h : IsAdmissible (S.length i) X.K) (x : X.C) : IsAdmissible (S.length i) (below X x).K :=
  h.quotient (BV.ConeAlgebra.onto x)

/-- If x is not zero, then X↾x is not trivial. -/
theorem nontrivial_below {X : LabelledStage N (S.B i)} {x : X.C} (n : x ≠ ⊥) :
    Nontrivial (below X x).C :=
  ⟨⊤, ⊥, fun e ↦ n (congrArg Subtype.val e)⟩

/-- Let M be an infinite set of at most κ labels, and let N be a subset of smaller size. Let X be an
admissible algebra over the base at i, with fewer than #M elements, some of which are labelled in N.
If the length of i is less than κ, then for each nonzero x in X there is a condition with this
length, and with fewer than #M labels, all of them in M, whose algebra extends X↾x by an
isomorphism. -/
theorem exists_condition_extending {X : LabelledStage N (S.B i)} (s : N ⊆ M) (n : ℵ₀ ≤ #M)
    (l : #N < #M) (small : #X.C < #M) (m : #M ≤ κ) (low : S.length i < κ)
    (ok : IsAdmissible (S.length i) X.K) {x : X.C} (z : x ≠ ⊥) :
    ∃ p : Condition κ S, p.dom ⊆ M ∧ #p.dom < #M ∧ p.length = S.length i ∧
      ∃ f : Extension (below X x) p.alg, Function.Bijective f.hom := by
  -- There are #M labels outside of N, and so there is an injection ι from X to M \ N.
  obtain ⟨ι⟩ : Nonempty (X.C ↪ ↥(M \ N)) := by
    by_contra e
    have few : #↥(M \ N) < #M := (lt_of_not_ge fun h ↦ e h).trans small
    have u : M ⊆ N ∪ (M \ N) := fun x h ↦ (em (x ∈ N)).imp id fun k ↦ ⟨h, k⟩
    exact (add_lt_of_lt n l few).not_ge ((mk_le_mk_of_subset u).trans (mk_union_le _ _))
  let dom : Set κ.ord.ToType := N ∪ Set.range fun x ↦ (ι x).val
  have domM : dom ⊆ M := Set.union_subset s (Set.range_subset_iff.mpr fun x ↦ (ι x).property.1)
  have few : #dom < #M := (mk_union_le _ _).trans_lt (add_lt_of_lt n l (mk_range_le.trans_lt small))
  -- On N we keep the given labels, and ι x is a new label for x.
  let lam (s : dom) : X.C := if h : s.val ∈ N then X.tag ⟨s, h⟩ else
    if h : ∃ x, (ι x).val = s then h.choose else ⊥
  have lamN (s : N) : lam ⟨s, .inl s.2⟩ = X.tag s := dite_eq_left s.2
  have lamI (x : X.C) : lam ⟨ι x, .inr ⟨x, rfl⟩⟩ = x := by
    have h : ∃ y, (ι y).val = (ι x).val := ⟨x, rfl⟩
    change (if _ : _ then _ else _) = _
    rw [dite_eq_right (ι x).property.2, dite_eq_left h]
    exact ι.injective (Subtype.ext h.choose_spec)
  let X' : LabelledStage dom (S.B i) := ⟨X.toStage, lam⟩
  obtain ⟨p, d, e, _, f, b⟩ := Condition.exists_of_algebra (X := below X' x)
    ⟨nontrivial_below (X := X') z, (BV.ConeAlgebra.onto x).comp fun x ↦ ⟨_, lamI x⟩,
      ok.below (X := X') x⟩ low (few.trans_le m)
  refine ⟨p, d.trans_subset domM, d ▸ few, e, f.comp (.ofSurjective (.id _) Function.surjective_id
    (fun s ↦ ⟨.inl s.2, congrArg (BV.ConeAlgebra.restrict x) (lamN s).symm⟩) fun _ ↦ rfl), b⟩

namespace Condition
variable {p q r t : Condition κ S}

/-- For every nonzero x in the algebra E of r there is an extension of r which forces x, with the
algebra E↾x. -/
theorem exists_restriction (r : Condition κ S) {x : r.alg.C} (n : x ≠ ⊥) :
    ∃ q, ∃ h : q ≤ r, hom h x = ⊤ := by
  obtain ⟨q, -, -, -, f, -⟩ := exists_of_algebra (X := below r.alg x) ⟨nontrivial_below n,
    (BV.ConeAlgebra.onto x).comp r.spec.1.exists_tag, r.spec.1.isAdmissible.below x⟩ r.length_lt
      r.mk_dom_lt
  refine ⟨q, ⟨f.comp (.toBelow x)⟩, ?_⟩
  rw [← hom_eq _ (f.comp (.toBelow x))]
  exact (congrArg f.hom (Extension.toBelow_eq_top x)).trans (map_top _)

/-! ### The algebra of a condition inside the completion

Let r extend p. The homomorphism from the algebra E of p to the algebra of r allows us to talk about
elements x of E as if they were statements of the forcing language: r forces x if x is sent to 1.
The least element x of E which is forced by r is the projection of 1. In this way the extensions of
p are projected to the nonzero elements of E, and we obtain a complete homomorphism from E to the
completion of the terminal forcing below p. In other words, a generic filter for the terminal
forcing which contains p induces a generic filter on E.
-/

/-- The projection from the extensions of p to the nonzero elements of its algebra, which sends r to
the least element which is forced by r. -/
def forcedPart (p : Condition κ S) :
    Posets.Projection {r // r ≤ p} (Posets.NonzeroElement p.alg.C) where
  toFun r := ⟨projection (hom r.2) ⊤, projection_ne_bot _ top_ne_bot⟩
  mono r r' l := (projection_le_iff _ _ _).mpr (by
    rw [hom_comp r'.2 l]
    exact (map_top _).ge.trans (OrderHomClass.mono (hom l)
      ((projection_le_iff (hom r'.2)).le_u_l ⊤)))
  lift r x h := by
    have n : hom r.2 x.val ≠ ⊥ := by
      rw [← top_inf_eq (hom r.2 x.val)]
      exact inf_map_ne_bot _ h x.2
    obtain ⟨t, k, e⟩ := exists_restriction r.val n
    exact ⟨⟨t, k.trans r.2⟩, k, (projection_le_iff _ _ _).mpr (by rw [hom_comp r.2 k, e])⟩

local notation "m" => (regularCompletionMap (P := Condition κ S))

/-- The completion of the terminal forcing below p, as a completion of the set of the extensions of
p. -/
def conePart (p : Condition κ S) : CompletionMap {r // r ≤ p} ↥(Set.Iic (m p)) where
  toFun r := ⟨m r.val, (m).monotone' r.2⟩
  monotone' _ _ l := (m).monotone' l
  ne_bot' r e := (m).ne_bot r.val (congrArg Subtype.val e)
  exists_le_le_of_inf_ne_bot' r r' n := by
    obtain ⟨t, a, b⟩ := (m).inf_ne_bot_iff.mp fun e ↦ n (Subtype.ext e)
    exact ⟨⟨t, a.trans r.2⟩, a, b⟩
  exists_le' b n := by
    obtain ⟨r, h, l⟩ := (m).exists_le_apply_le_of_le (fun e ↦ n (Subtype.ext e)) b.2
    exact ⟨⟨r, h⟩, l⟩

/-- The complete homomorphism from the algebra of a condition p to the completion of the terminal
forcing below p. -/
def toCompletion (p : Condition κ S) : CompleteLatticeHom p.alg.C ↥(Set.Iic (m p)) :=
  BV.inducedHom p.forcedPart (Posets.NonzeroElement.inclusionMap _) p.conePart

/-- An extension r of p lies below the Boolean value of x if and only if it forces x. -/
theorem le_toCompletion_iff (h : r ≤ p) (x : p.alg.C) :
    m r ≤ (toCompletion p x).val ↔ hom h x = ⊤ :=
  (BV.le_inducedHom_iff p.forcedPart (Posets.NonzeroElement.inclusionMap _) p.conePart x
    ⟨r, h⟩).trans ((projection_le_iff (hom h) ⊤ x).trans top_le_iff)

/-- An inequality b ≤ c in the completion, where b lies below p, can be checked at the extensions of
p. -/
theorem le_of_forall_extension {b c : RegularCompletion (Condition κ S)} (hb : b ≤ m p)
    (h : ∀ r ≤ p, m r ≤ b → m r ≤ c) : b ≤ c := by
  refine (m).le_of_forall_le_imp_le fun r l ↦ (m).le_of_forall_le_exists_le fun s sr ↦ ?_
  have sb := ((m).monotone sr).trans l
  obtain ⟨t, ts, tp⟩ := (m).inf_ne_bot_iff.mp ((m).inf_ne_bot_of_le (sb.trans hb))
  exact ⟨t, ts, h t tp (((m).monotone ts).trans sb)⟩

/-- If q extends p, then the value of an element x of the algebra of p agrees below q with the value
of its image in the algebra of q. -/
theorem toCompletion_hom (h : q ≤ p) (x : p.alg.C) :
    m q ⊓ (toCompletion p x).val = (toCompletion q (hom h x)).val := by
  refine le_antisymm (le_of_forall_extension (p := q) inf_le_left fun r hr l ↦ ?_)
    (le_of_forall_extension (p := q) (toCompletion q _).2 fun r hr l ↦ le_inf ((m).monotone hr) ?_)
  · rw [le_toCompletion_iff hr, ← hom_comp h hr]
    exact (le_toCompletion_iff (hr.trans h) x).mp (l.trans inf_le_right)
  · rw [le_toCompletion_iff (hr.trans h), hom_comp h hr]
    exact (le_toCompletion_iff hr _).mp l

end Condition

/-! ### The number of conditions

A condition is determined by its length and by relations between its labels and the elements of its
base. So there are only few conditions if the labels belong to a small set, and if we have a bound
for the lengths and for the sizes of the bases. Here it is important that different indices have
different lengths, so that the length determines the base.
-/

/-- A condition p is small for c if and only if its length is less than c, its base has fewer than c
elements, and its labels are fewer than c ordinals below c. -/
structure Condition.IsSmall (c : Cardinal.{u}) (p : Condition κ S) : Prop where
  length_lt : p.length < c
  mk_base_lt : #(S.B p.i) < c
  mk_dom_lt : #p.dom < c
  lt_of_mem : ∀ s ∈ p.dom, s.toOrd.val < c.ord

/-- A condition which is small for c is small for every larger cardinal. -/
theorem Condition.IsSmall.mono {p : Condition κ S} (h : p.IsSmall c) {r : Cardinal.{u}}
    (l : c ≤ r) : p.IsSmall r :=
  ⟨h.1.trans_le l, h.2.trans_le l, h.3.trans_le l, fun s m ↦ (h.4 s m).trans_le (ord_le_ord.mpr l)⟩

/-- The labels below c. -/
def labelsBelow (κ c : Cardinal.{u}) := {s : κ.ord.ToType | s.toOrd.val < c.ord}

/-- The enumeration of the labels below c by the ordinals below c. -/
def enumerateLabels (e : c ≤ κ) : c.ord.ToType ≃ ↥(labelsBelow κ c) where
  toFun j := ⟨Ordinal.ToType.mk ⟨j.toOrd.val, j.toOrd.property.trans_le (ord_le_ord.mpr e)⟩, by
    change (Ordinal.ToType.mk _).toOrd.val < c.ord
    rw [Ordinal.ToType.toOrd, Ordinal.ToType.mk.symm_apply_apply]
    exact j.toOrd.property⟩
  invFun z := Ordinal.ToType.mk ⟨z.val.toOrd.val, z.property⟩
  left_inv j := by
    simp only [Ordinal.ToType.toOrd, Ordinal.ToType.mk.symm_apply_apply, Subtype.coe_eta,
      Ordinal.ToType.mk.apply_symm_apply]
  right_inv z := by
    apply Subtype.ext
    simp only [Ordinal.ToType.toOrd, Ordinal.ToType.mk.symm_apply_apply, Subtype.coe_eta,
      Ordinal.ToType.mk.apply_symm_apply]

/-- There are c labels below c. -/
theorem mk_labelsBelow (e : c ≤ κ) : #(labelsBelow κ c) = c :=
  (Cardinal.mk_congr (enumerateLabels e).symm).trans (mk_ord_toType _)

/-- The enumerations for two cardinals agree on common ordinals. -/
theorem enumerateLabels_agree {b : Cardinal.{u}} {e : c ≤ κ} {f : b ≤ κ} {i : c.ord.ToType}
    {a : b.ord.ToType} (h : a.toOrd.val = i.toOrd.val) :
    (enumerateLabels f a).val = (enumerateLabels e i).val :=
  congrArg Ordinal.ToType.mk (Subtype.ext h)

/-- Suppose that different indices have different lengths. If c ≤ κ, and τ > c is a strong limit
cardinal, then there are fewer than τ conditions which are small for c. -/
theorem mk_conditions_lt {τ : Cardinal.{u}} (inj : Function.Injective S.length) (l : c ≤ κ)
    (t : τ.IsStrongLimit) (u : c < τ) : #{p : Condition κ S // p.IsSmall c} < τ := by
  -- A condition is coded by its length, by its labels and their ordering, and by the relation
  -- between elements of the base and labels, where we enumerate the base by ordinals below c.
  let L := labelsBelow κ c
  have hL : #L < τ := (mk_labelsBelow l).trans_lt u
  let e (i : S.I) (h : #(S.B i) < c) : S.B i ↪ c.ord.ToType :=
    Classical.choice (h.le.trans_eq (mk_ord_toType _).symm)
  let f (p : {p : Condition κ S // p.IsSmall c}) :
      c.ord.ToType × Set (L × L) × Set (c.ord.ToType × L) × Set L :=
    (.mk ⟨p.1.length.ord, ord_lt_ord.mpr p.2.length_lt⟩,
      {x | ∃ s t : p.1.dom, p.1.le' s t ∧ s.val = x.1 ∧ t.val = x.2},
      {x | ∃ b, ∃ s : p.1.dom, p.1.denotes b s ∧ e p.1.i p.2.mk_base_lt b = x.1 ∧ s.val = x.2},
      {s | s.val ∈ p.1.dom})
  have code : Function.Injective f := by
    rintro ⟨⟨i, N, a, b, _, _, _⟩, h⟩ ⟨⟨i', N', a', b', _, _, _⟩, h'⟩ z
    obtain rfl : i = i' := inj (ord_injective (congrArg Subtype.val
      (Ordinal.ToType.mk.injective (congrArg Prod.fst z))))
    have low (s) (m : s ∈ N) : s ∈ L := h.lt_of_mem s m
    have low' (s) (m : s ∈ N') : s ∈ L := h'.lt_of_mem s m
    have dom := Set.ext_iff.mp (congrArg (fun x ↦ x.2.2.2) z)
    obtain rfl : N = N' := Set.ext fun s ↦
      ⟨fun m ↦ (dom ⟨s, low s m⟩).mp m, fun m ↦ (dom ⟨s, low' s m⟩).mpr m⟩
    have eq := Set.ext_iff.mp (congrArg (fun x ↦ x.2.1) z)
    have den := Set.ext_iff.mp (congrArg (fun x ↦ x.2.2.1) z)
    obtain rfl : a = a' := by
      funext s t
      have := eq (⟨s, low _ s.2⟩, ⟨t, low _ t.2⟩)
      simpa [f, Subtype.ext_iff] using this
    obtain rfl : b = b' := by
      funext x s
      have := den (e i h.mk_base_lt x, ⟨s, low _ s.2⟩)
      simpa [f, Subtype.ext_iff] using this
    rfl
  have prod {X Y : Type u} (a : #X < τ) (b : #Y < τ) : #(X × Y) < τ := by
    rw [mk_prod, lift_id, lift_id]
    exact mul_lt_of_lt t.aleph0_le a b
  have pow {X : Type u} (a : #X < τ) : #(Set X) < τ := mk_set.trans_lt (t.isStrongPrelimit a)
  have hc := (mk_ord_toType c).trans_lt u
  exact (mk_le_of_injective code).trans_lt
    (prod hc (prod (pow (prod hL hL)) (prod (pow (prod hc hL)) (pow hL))))

/-- Let κ be inaccessible, and let all bases have fewer than κ elements. Then every condition is
small for some cardinal below κ. -/
theorem Condition.exists_isSmall (g : κ.IsInaccessible) (small : ∀ i, #(S.B i) < κ)
    (p : Condition κ S) : ∃ r < κ, p.IsSmall r := by
  let b (s : p.dom) : Cardinal.{u} := succ s.val.toOrd.val.card
  have hb : (⨆ s, b s) < κ := iSup_lt_of_lt_cof_ord
    (p.mk_dom_lt.trans_eq g.isRegular.cof_ord.symm) fun s ↦
      g.isStrongLimit.isSuccLimit.succ_lt (lt_ord.mp s.val.toOrd.property)
  refine ⟨succ (max (max p.length #(S.B p.i)) (max #p.dom (⨆ s, b s))),
    g.isStrongLimit.isSuccLimit.succ_lt
      (max_lt (max_lt p.length_lt (small _)) (max_lt p.mk_dom_lt hb)),
    lt_succ_of_le ((le_max_left _ _).trans (le_max_left _ _)),
    lt_succ_of_le ((le_max_right _ _).trans (le_max_left _ _)),
    lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _)), fun s m ↦ lt_ord.mpr ?_⟩
  exact (lt_succ _).trans_le ((le_ciSup (f := b) Cardinal.bddAbove_of_small ⟨s, m⟩).trans
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_succ _)))

end TreeProperty.TerminalForcing
