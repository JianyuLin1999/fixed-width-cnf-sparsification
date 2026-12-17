import BlockedVertices

/-!
# Extracting a bounded witness for a nonzero high-order difference
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}


def row (F : Finset (Point n)) (Y : Point n) :=
  univ.filter fun v => v ∉ Y ∧ insert v Y ∈ F

theorem mem_row {v : Fin n} : v ∈ row F Y ↔ v ∉ Y ∧ insert v Y ∈ F := by
  simp only [row,mem_filter,mem_univ,true_and]

theorem blocked {v : Fin n} (hr : Ranked h F) (hf : Free F C)
    (hb : ¬ Free F (insert v C)) :
    ∃ Y ⊆ C, Y.card < h ∧ v ∈ row F Y := by
  unfold Free at hb
  push Not at hb
  obtain ⟨E,he,hc⟩ := hb
  have hv : v ∈ E := by
    by_contra hv
    exact hf _ he fun x hx => (mem_insert.mp (hc hx)).resolve_left (by rintro rfl; exact hv hx)
  refine ⟨E.erase v,?_,?_,mem_row.mpr ⟨notMem_erase _ _,by rwa [insert_erase hv]⟩⟩
  · exact fun _ hx => (mem_insert.mp (hc (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  exact (card_lt_card (erase_ssubset hv)).trans_le (hr E he).2

def Fan (F : Finset (Point n)) (C P : Point n) :=
  ∀ v ∈ P, ¬ Free F (insert v C)

theorem fan_disjoint {P : Point n} (hf : Free F C) (hp : Fan F C P) : Disjoint C P := by
  exact disjoint_left.mpr fun v hv h => hp v h (by rwa [insert_eq_of_mem hv])

theorem small_center {P : Point n} (hr : Ranked h F) (hf : Free F C)
    (hp : Fan F C P) : ∃ Y ⊆ C, Y.card+P.card ≤ h*P.card ∧ Fan F Y P := by
  have hx (v) (hv : v ∈ P) := blocked hr hf (hp v hv)
  choose! Z hz hs hv using hx
  let Y := P.biUnion Z
  refine ⟨Y,biUnion_subset.mpr hz,?_,?_⟩
  · have ht : Y.card ≤ P.card*(h-1) := by
      apply card_biUnion_le.trans
      simpa only [smul_eq_mul] using sum_le_card_nsmul P (fun v => (Z v).card) (h-1)
        (fun v h => by have := hs v h; omega)
    by_cases h₀ : h = 0
    · have he : P = ∅ := eq_empty_of_forall_notMem fun v h => by have := hs v h; omega
      simp [he] at ht ⊢
      exact ht
    rw [mul_comm h,show P.card*h = P.card*(h-1)+P.card by
      rw [← Nat.mul_succ,show (h-1).succ = h by omega]]
    omega
  intro v hm h
  exact h _ (mem_row.mp (hv v hm)).2 (insert_subset_insert _ (subset_biUnion_of_mem Z hm))

def witness (F : Finset (Point n)) (h u : ℕ) (X : Point n) :=
  ∃ C ⊆ X, Free F C ∧ ∃ P ⊆ X, P.card = u ∧ C.card+u ≤ h*u ∧ Fan F C P

theorem high (hr : Ranked h F) (hh : 0 < h) (hs : S ⊆ X)
    (hc : h*u ≤ S.card) (hd : diff (val F) S ≠ 0) : witness F h u X := by
  obtain ⟨Y,_,hy,hf,P,hp,hs',hb⟩ := blocking (C:=∅) (S:=S) hr (by simpa using hd)
  rw [empty_union] at hy
  obtain ⟨Q,hq,hQ⟩ := exists_subset_card_eq (Nat.le_of_mul_le_mul_left (hc.trans hs') hh)
  obtain ⟨C,hc,hw,hh'⟩ := small_center (P:=Q) hr hf (fun v hv => hb v (hq hv))
  rw [hQ] at hw
  exact ⟨C,hc.trans (hy.trans hs),hf.mono hc,Q,hq.trans (hp.trans hs),hQ,hw,hh'⟩

def trunc (F : Finset (Point n)) (t : ℕ) (X : Point n) :=
  ∑ S ∈ X.powerset with S.card < t, diff (val F) S

theorem trunc_eq (hr : Ranked h F) (hh : 0 < h) (hs : S ⊆ X)
    (hw : ¬witness F h u X) : trunc F (h*u) S = val F S := by
  apply Eq.trans _ (invert (val F) S)
  apply sum_subset (filter_subset _ _)
  intro T ht ht'
  exact not_ne_iff.mp fun hd => hw (high hr hh ((mem_powerset.mp ht).trans hs)
    (le_of_not_gt fun ht₀ => ht' (mem_filter.mpr ⟨ht,ht₀⟩)) hd)

end
end Typical.Survival
