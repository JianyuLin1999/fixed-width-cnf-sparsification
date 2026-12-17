import LayerRead

/-!
# Deterministic trimming at a common absolute threshold

A fixed member of the dictionary determines one subgraph, independently
of the host. If the union has at most t false positives this subgraph
has no false edge. The loss is at most Vt points per member.
-/
namespace Typical.Trim
open Finset Extensions Moments Packing Signal Induced Filter
open scoped Classical Topology
noncomputable section
variable {n k j M : ℕ} {t δ T : ℝ} {H : Graph n k} {W U : Finset (Point n)}
variable {D A : Dictionary n}

def slice (j : ℕ) (W : Finset (Point n)) := W.filter fun X => X.card = j

def shadow (k j : ℕ) (t : ℝ) (W : Finset (Point n)) : Graph n k :=
  univ.filter fun e =>
    t < (((slice j W).filter (fun X => e ∈ edges n k X)).card:ℝ)

theorem clean (hw : W ⊆ U)
    (h : ((U \ solutions (edges n k) H).card:ℝ) ≤ t) (j : ℕ) :
    shadow k j t W ⊆ H := by
  intro e he
  by_contra he'
  apply (mem_filter.mp he).2.not_ge
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro X hx
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  exact mem_sdiff.mpr ⟨hw (mem_filter.mp hx).1, fun hs => he' ((mem_filter.mp hs).2 hm)⟩

theorem loss (ht : 0 ≤ t) (W : Finset (Point n)) (k j : ℕ) :
    (((slice j W \ layer j (shadow k j t W)).card):ℝ) ≤ n.choose k*t := by
  let D := shadow k j t W
  let B := fun e : Edge n k => if e ∈ D then (∅ : Finset (Point n))
    else (slice j W).filter (fun X => e ∈ edges n k X)
  have hu : slice j W \ layer j D ⊆ univ.biUnion B := by
    intro X hx
    obtain ⟨hx,hs⟩ := mem_sdiff.mp hx
    have hn : ¬edges n k X ⊆ D := fun h =>
      hs (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,(mem_filter.mp hx).2⟩)
    obtain ⟨e,he,hne⟩ := not_subset.mp hn
    exact mem_biUnion.mpr ⟨e,mem_univ _,by
      rw [show B e = _ from if_neg hne]
      exact mem_filter.mpr ⟨hx,he⟩⟩
  have hc (e : Edge n k) (_ : e ∈ univ) : ((B e).card:ℝ) ≤ t := by
    unfold B
    split
    · simpa using ht
    · rename_i he
      exact le_of_not_gt (fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩))
  apply (Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hu).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum hc).trans_eq
  rw [sum_const,card_univ,edge_count,nsmul_eq_mul]

theorem trim_cover (ht : 0 ≤ t)
    (h : (distance (A.biUnion id) (solutions (edges n k) H):ℝ) ≤ t) (j : ℕ) :
    (∀ W ∈ A, shadow k j t W ⊆ H) ∧
      ((layer j H \ A.biUnion (fun W : Finset (Point n) => layer j (shadow k j t W))).card:ℝ) ≤
        t + A.card*(n.choose k*t) := by
  let S := solutions (edges n k) H
  let U := A.biUnion id
  let A' := fun W : Finset (Point n) => layer j (shadow k j t W)
  have hh : ((S \ U).card:ℝ) + (U \ S).card ≤ t := by
    rwa [← Nat.cast_add]
  constructor
  · exact fun W hw => clean (fun X hx => mem_biUnion.mpr ⟨W,hw,hx⟩)
      ((le_add_of_nonneg_left (by positivity)).trans hh) j
  let B := fun W => slice j W \ A' W
  have hs : layer j H \ A.biUnion A' ⊆ (S \ U) ∪ A.biUnion B := by
    intro X hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hj⟩ := mem_filter.mp hx
    by_cases hu : X ∈ U
    · obtain ⟨W,hw,hm⟩ := mem_biUnion.mp hu
      exact mem_union_right _ (mem_biUnion.mpr ⟨W,hw,mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨hm,hj⟩,fun h' => hn (mem_biUnion.mpr ⟨W,hw,h'⟩)⟩⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hu⟩)
  apply (Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))).trans
  rw [Nat.cast_add,Nat.cast_sum]
  apply add_le_add ((le_add_of_nonneg_right (by positivity)).trans hh)
  apply (sum_le_sum (fun W (_ : W ∈ A) => loss ht W k j)).trans_eq
  rw [sum_const,nsmul_eq_mul]

theorem member (hp : Plentiful j H) (ht : 0 ≤ T)
    (hM : (1+4*(M:ℝ))*T < ideal n k 0 j/2)
    (hδ : δ*(solutions (edges n k) H).card ≤ T/((n.choose k:ℝ)+1))
    (h : represents D M δ (solutions (edges n k) H)) :
    ∃ W ∈ D, shadow k j (T/((n.choose k:ℝ)+1)) W ⊆ H ∧
      3*T ≤ ((layer j (shadow k j (T/((n.choose k:ℝ)+1)) W)).card:ℝ) := by
  obtain ⟨A,hA,hc,he⟩ := h
  let t := T/((n.choose k:ℝ)+1)
  have ht₀ : 0 ≤ t := by unfold t; positivity
  obtain ⟨hclean,hl⟩ := trim_cover ht₀ (he.trans hδ) j
  by_contra! hn
  let B := fun W : Finset (Point n) => layer j (shadow k j t W)
  have hh : ((layer j H).card:ℝ) ≤ ((layer j H \ A.biUnion B).card:ℝ) + (A.biUnion B).card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=layer j H) (t:=A.biUnion B))
  have hu : ((A.biUnion B).card:ℝ) ≤ A.card*(3*T) := by
    apply (Nat.cast_le (α:=ℝ) |>.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum (fun W (hw : W ∈ A) => (hn W (hA hw) (hclean W hw)).le)).trans_eq
    rw [sum_const,nsmul_eq_mul]
  have hv : ((n.choose k:ℝ)+1)*t = T := mul_div_cancel₀ _ (by positivity)
  have hf : (n.choose k:ℝ)*t ≤ T := by linarith
  have hg : t ≤ T := by unfold t; exact div_le_self ht (by simp)
  have ha := (hh.trans (add_le_add hl hu)).trans
    (add_le_add (add_le_add hg (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))) le_rfl)
  unfold Plentiful at hp
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) ht]

end
end Typical.Trim
