import CountingAlerts

/-!
# Lifting a designation along all clone choices at once
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {L : Finset (V × Fin m)} {T : Graph (V × Fin m)}
  {J : V → Graph V} {K : V × Fin m → Graph (V × Fin m)}
  {t₀ : V → Fin m} {z : V × Fin m}

variable [Fintype V]

def rowHeads (J : V → Graph V) (z : V × Fin m) : Graph (V × Fin m) :=
  (blow (J z.1) m).filter fun E => z ∈ E

theorem lift_points (m : ℕ) (hj : Points W H J) :
    Points (W ×ˢ univ) (blow H m) (rowHeads J) := by
  constructor
  · intro D hd
    obtain ⟨E,he,t,rfl⟩ := in_blow.mp hd
    obtain ⟨v,hv,hm⟩ := hj.1 E he
    refine ⟨(v,t v),mem_product.mpr ⟨hv,mem_univ _⟩,mem_filter.mpr ?_⟩
    exact ⟨in_blow.mpr ⟨E,hm,t,rfl⟩,in_copy.mpr ⟨(hj.2 v hv E hm).1,rfl⟩⟩
  · intro z hz D hd
    obtain ⟨h,k⟩ := mem_filter.mp hd
    obtain ⟨E,he,t,rfl⟩ := in_blow.mp h
    exact ⟨k,in_blow.mpr ⟨E,(hj.2 _ (mem_product.mp hz).1 _ he).2,t,rfl⟩⟩

theorem sees_row (hm : 0 < m) (J : V → Graph V) (L : Finset (V × Fin m))
    (v : V) (i : Fin m) (hs : ∀ E ∈ J v, v ∈ E) :
    Legal (rowHeads J (v,i)) (insert (v,i) L) ↔ Legal (J v) (insert v (downstairs L)) := by
  have he : downstairs (insert (v,i) L) = insert v (downstairs L) := by simp [downstairs]
  rw [←he,←blow_legal _ hm]
  constructor
  · intro hl D hd hh
    obtain ⟨E,hm,t,rfl⟩ := in_blow.mp hd
    apply hl _ (mem_filter.mpr ⟨in_blow.mpr ⟨E, hm,update t v i,rfl⟩,
      in_copy.mpr ⟨hs E hm,update_self _ _ _⟩⟩)
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    by_cases h : w = v
    · simp [h]
    · rw [update_of_ne h]
      exact hh (in_copy.mpr ⟨hw,rfl⟩)
  · exact fun h _ he => h _ (mem_filter.mp he).1

theorem lift_alerts (hm : 0 < m) (hj : Points W H J) (L : Finset (V × Fin m)) :
    alerts (W ×ˢ univ) (rowHeads J) L = m * alerts W J (downstairs L) := by
  rw [alerts,sum_product,alerts,mul_sum]
  apply sum_congr rfl
  intro v hv
  have hh : ∀ i : Fin m, fired (rowHeads J (v,i)) (insert (v,i) L) =
      fired (J v) (insert v (downstairs L)) := by
    intro i
    simp only [fired,okay,sees_row hm J L v i (fun E he => (hj.2 v hv E he).1)]
  simp_rw [hh]
  simp

theorem lift_pressure (hm : 0 < m) (hj : Points W H J) (a : ℝ) :
    pressure (W ×ˢ univ) a (rowHeads J (m:=m)) = m * pressure W (m*a) J := by
  unfold pressure
  rw [←collapse_law W m,←law_scale]
  exact law_congr (fun X _ => lift_alerts hm hj X) a



end
end Flagship.Containers.Routing
