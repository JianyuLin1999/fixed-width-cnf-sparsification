import BlockMean

/-!
# A one-sided clique counting lemma with unordered face tests

A test discards all k-sets containing any of a list of forbidden proper
faces. Products in a clique derivative are mixtures of these tests.
-/
namespace Typical.Face
open Finset Blocks
open scoped Classical
noncomputable section
variable {n k p j : ℕ}

def faces (n k : ℕ) : Finset (Point n) :=
  (range k).biUnion (sets n)
@[simp] theorem mem_faces {X : Point n} : X ∈ faces n k ↔ X.card < k := by
  simp [faces]

theorem faces_card (k : ℕ) (hn : 1 ≤ n) :
    (faces n k).card ≤ k * n^(k-1) := by
  calc
    _ ≤ ∑ i ∈ range k, (sets n i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range k, n^(k-1) := by
      refine sum_le_sum fun i hi => ?_
      rw [card_sets]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn (by
        have := mem_range.mp hi; omega))
    _ = _ := by simp

def avoid (k : ℕ) (B : Finset (Point n)) : Graph n k :=
  univ.filter fun e => ∀ U ∈ B, ¬ U ⊆ e.val

def tests (n k : ℕ) : Finset (Graph n k) :=
  (faces n k).powerset.image (avoid k)

theorem tests_card (n k : ℕ) :
    (tests n k).card ≤ 2^(faces n k).card :=
  card_image_le.trans (card_powerset _).le

theorem skip {Q : Graph n k} (hq : Q ∈ tests n k) {U : Point n} (hu : U.card < k) :
    Q.filter (fun e => ¬ U ⊆ e.val) ∈ tests n k := by
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hq
  refine mem_image.mpr ⟨insert U B,mem_powerset.mpr
    (insert_subset (mem_faces.mpr hu) (mem_powerset.mp hb)),?_⟩
  ext e
  simp [avoid,and_comm]

theorem test_disjoint (hk : 2 ≤ k) (Y : Point n) :
    (univ.filter fun e : Edge n k => Disjoint e.val Y) ∈ tests n k := by
  let B := Y.image (fun v => ({v} : Point n))
  have hs : B ⊆ faces n k := by
    intro U hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    rw [mem_faces, card_singleton]
    omega
  refine mem_image.mpr ⟨B,mem_powerset.mpr hs,?_⟩
  ext e
  simp [avoid,B,disjoint_right]

/-- The multiplier for a variable edge is one exactly when the given
test face is not contained in it, unless the coefficient is itself one. -/
theorem weighted_test (h : Edge n k → ℝ) {err : ℝ}
    (hh : ∀ Q ∈ tests n k, ∑ e ∈ Q, h e ≤ err)
    (Z : Finset (Point n)) (Y : Point n) (hs : ∀ U ∈ Z, (U \ Y).card < k)
    {f : Point n → ℝ} (hf : ∀ U ∈ Z, f U ∈ Set.Icc (0:ℝ) 1)
    (Q : Graph n k) (hq : Q ∈ tests n k) :
    (∑ e ∈ Q, (∏ U ∈ Z, if U \ Y ⊆ e.val then f U else 1) * h e) ≤ err := by
  induction Z using Finset.induction_on generalizing Q with
  | empty => simpa using hh Q hq
  | @insert U Z hU ih =>
    have hfU := hf U (mem_insert_self U Z)
    have hi := ih (fun V hV => hs V (mem_insert_of_mem hV))
      (fun V hV => hf V (mem_insert_of_mem hV))
    let Q' := Q.filter (fun e => ¬ U \ Y ⊆ e.val)
    have hq' : Q' ∈ tests n k := skip hq (hs U (mem_insert_self U Z))
    let g := fun e : Edge n k => (∏ V ∈ Z, if V \ Y ⊆ e.val then f V else 1) * h e
    calc
      _ = f U * (∑ e ∈ Q, g e) + (1-f U) * ∑ e ∈ Q', g e := by
        unfold Q'
        rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        rw [prod_insert hU]
        unfold g
        by_cases he : U \ Y ⊆ e.val
        · rw [if_pos he,if_neg (not_not.mpr he)]
          ring
        · rw [if_neg he,if_pos he]
          ring
      _ ≤ f U * err + (1-f U) * err := add_le_add
        (mul_le_mul_of_nonneg_left (hi Q hq) hfU.1)
        (mul_le_mul_of_nonneg_left (hi Q' hq') (sub_nonneg.mpr hfU.2))
      _ = err := by ring

def outer (k : ℕ) (Y : Point n) : Finset (Point n) :=
  (sets n k).filter fun U => ¬ Disjoint U Y

theorem outer_face (Y : Point n) (U : Point n) (hu : U ∈ outer k Y) :
    (U \ Y).card < k := by
  obtain ⟨hc,hd⟩ := mem_filter.mp hu
  have hp := mem_sets.mp hc
  have hsub : U \ Y ⊆ U := sdiff_subset
  have hne : U \ Y ≠ U := by
    intro he
    have h : Disjoint (U \ Y) Y := disjoint_sdiff_self_left
    exact hd (he ▸ h)
  rw [← hp]
  exact lt_of_le_of_ne (card_le_card hsub) (fun h => hne (eq_of_subset_of_card_le hsub h.ge))

theorem other_positions (Y : Point n) (e : Edge n k) (he : Disjoint e.val Y) :
    ((e.val ∪ Y).powersetCard k).erase e.val =
      (outer k Y).filter (fun U => U \ Y ⊆ e.val) := by
  have hc := (mem_powersetCard.mp e.property).2
  ext U
  rw [mem_erase,mem_powersetCard,mem_filter,outer,mem_filter,mem_sets]
  constructor
  · rintro ⟨hn,hs,hu⟩
    have h : U \ Y ⊆ e.val := by
      intro v hv
      exact (mem_union.mp (hs (mem_sdiff.mp hv).1)).resolve_right (mem_sdiff.mp hv).2
    refine ⟨⟨hu,fun hd => hn (eq_of_subset_of_card_le ?_ (by omega))⟩,h⟩
    intro v hv
    exact h (mem_sdiff.mpr ⟨hv,disjoint_left.mp hd hv⟩)
  · rintro ⟨⟨hu,hd⟩,hs⟩
    refine ⟨fun he' => hd (he' ▸ he),?_,hu⟩
    intro v hv
    by_cases h : v ∈ Y
    · exact mem_union_right _ h
    · exact mem_union_left _ (hs (mem_sdiff.mpr ⟨hv,h⟩))

end
end Typical.Face

namespace Typical.Face
open Finset Blocks
open scoped Classical
noncomputable section
variable {n k p : ℕ}

def mass (p k : ℕ) (f : Point n → ℝ) : ℝ :=
  ∑ X ∈ sets n p, ∏ U ∈ X.powersetCard k, f U

def gradient (p k : ℕ) (f h : Point n → ℝ) : ℝ :=
  ∑ X ∈ sets n p, ∑ U ∈ X.powersetCard k, (∏ V ∈ (X.powersetCard k).erase U, f V) * h U

theorem gradient_le (hk : 2 ≤ k) (hp : k ≤ p) (f h : Point n → ℝ)
    (hf : ∀ U ∈ sets n k, f U ∈ Set.Icc (0:ℝ) 1)
    {err : ℝ} (hh : ∀ Q ∈ tests n k, ∑ e ∈ Q, h e.val ≤ err) :
    gradient p k f h ≤ (n.choose (p-k):ℝ) * err := by
  let j := p-k
  have he : gradient p k f h =
      ∑ Y ∈ sets n j, ∑ e : Edge n k, if Disjoint e.val Y then
        (∏ V ∈ ((e.val ∪ Y).powersetCard k).erase e.val, f V) * h e.val else 0 := by
    rw [← edge_swap (k:=k) (j:=j)
      (fun U Y => (∏ V ∈ ((U ∪ Y).powersetCard k).erase U, f V) * h U)]
    have ha : k+j = p := Nat.add_sub_of_le hp
    rw [ha]
    refine sum_congr rfl fun X _ => sum_congr rfl fun U hu => ?_
    rw [union_sdiff_of_subset (mem_powersetCard.mp hu).1]
  rw [he]
  calc
    _ ≤ ∑ _Y ∈ sets n j, err := by
      refine sum_le_sum fun Y _ => ?_
      rw [← sum_filter]
      refine le_trans ?_ (weighted_test (fun e : Edge n k => h e.val) hh (outer k Y) Y
        (outer_face Y) (f:=f) (fun U hu => hf U (mem_filter.mp hu).1) _
        (test_disjoint hk Y))
      apply sum_le_sum
      intro e he
      rw [other_positions Y e (mem_filter.mp he).2,prod_filter]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_sets]

theorem gradient_deriv (p k : ℕ) (g h : Point n → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => mass p k (fun U => g U + t * h U))
      (gradient p k (fun U => g U + x * h U) h) x := by
  unfold mass gradient
  apply HasDerivAt.fun_sum
  intro X _
  have ht : ∀ U ∈ X.powersetCard k,
      HasDerivAt (fun t : ℝ => g U + t * h U) (h U) x :=
    fun U _ => by simpa using (((hasDerivAt_id' x).mul_const (h U)).const_add (g U))
  simpa only [smul_eq_mul] using HasDerivAt.fun_finsetProd ht

/-- A one-sided bound suffices because all remaining factors along
the interpolation stay in the unit interval. -/
theorem mass_le (hk : 2 ≤ k) (hp : k ≤ p) (f g : Point n → ℝ)
    (hf : ∀ U ∈ sets n k, f U ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ U ∈ sets n k, g U ∈ Set.Icc (0:ℝ) 1)
    {err : ℝ} (hh : ∀ Q ∈ tests n k, ∑ e ∈ Q, (f e.val - g e.val) ≤ err) :
    mass p k f ≤ mass p k g + n.choose (p-k) * err := by
  let h := fun U => f U - g U
  let W := fun t : ℝ => mass p k (fun U => g U + t*h U)
  let V := fun t : ℝ => gradient p k (fun U => g U + t*h U) h
  have hd : ∀ t, HasDerivAt W (V t) t := gradient_deriv p k g h
  have hc : Continuous W := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope W V (show (0:ℝ)<1 by norm_num)
    hc.continuousOn (fun t _ => hd t)
  have h0 : W 0 = mass p k g := by simp [W]
  have h1 : W 1 = mass p k f := by simp [W,h]
  rw [h0,h1,sub_zero,div_one] at he
  have hd' : ∀ U ∈ sets n k, g U + c*h U ∈ Set.Icc (0:ℝ) 1 := by
    intro U hu
    obtain ⟨fl,fr⟩ := hf U hu
    obtain ⟨gl,gr⟩ := hg U hu
    obtain ⟨cl,cr⟩ := hc'
    unfold h
    constructor <;> nlinarith
  have hb : V c ≤ (n.choose (p-k):ℝ) * err := gradient_le hk hp _ h hd' hh
  linarith

end
end Typical.Face
