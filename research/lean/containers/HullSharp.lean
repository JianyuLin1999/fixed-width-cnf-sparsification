import HullFlow

/-!
# A rank-free inequality with sharp comparison constant
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}


theorem weighted (he : ∀ E ∈ H, E.Nonempty) (hq : ∀ v, 0 ≤ q v) :
    ∃ G, Covers G H ∧ ∀ t : ℝ, 0 ≤ t →
      t * price q G ≤ Real.log (poly H (flow q t)) - Real.log (poly H q) := by
  obtain ⟨G,hg,h⟩ := trial he q
  exact ⟨G,hg,fun _ ht => growth hq h ht⟩

def ordinary (H : Graph V) (t : ℝ) : ℝ := ∑ X ∈ hull H, t^X.card

theorem constant (H : Graph V) (t : ℝ) :
    poly H (fun _ => t) = ordinary H t := by simp [poly,ordinary]

theorem uniform (he : ∀ E ∈ H, E.Nonempty) (hp : 0 < p) :
    ∃ G, Covers G H ∧ ∀ b : ℝ, p ≤ b →
      (Real.log (1+b) - Real.log (1+p)) * price (fun _ => p) G ≤
        p * (Real.log (ordinary H b) - Real.log (ordinary H p)) := by
  obtain ⟨G,hg,h⟩ := weighted he (fun _ => hp.le)
  refine ⟨G,hg,fun b hb => ?_⟩
  have hb' := hp.trans_le hb
  have hl : 0 ≤ Real.log (1+b) - Real.log (1+p) :=
    sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
  let t := (Real.log (1+b) - Real.log (1+p))/p
  have hs : flow (fun _ : V => p) t = fun _ => b := by
    funext x
    rw [flow,show t*p = Real.log (1+b) - Real.log (1+p) from div_mul_cancel₀ _ hp.ne',
      Real.exp_sub,Real.exp_log (by positivity),Real.exp_log (by positivity),
      mul_div_cancel₀ _ (show 1+p ≠ 0 by positivity)]
    ring
  have hw := h t (div_nonneg hl hp.le)
  rw [hs,constant,constant] at hw
  unfold t at hw
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hw
  exact hw.trans_eq (mul_comm _ _)

omit [DecidableEq V] in
theorem singleton_price (v : V) (hg : Covers G {{v}}) (p : ℝ) :
    price (fun _ => p) G = p := by
  have hh (F : Finset V) (hf : F ∈ G) : F = {v} := by
    obtain ⟨hn,E,he,hs⟩ := hg.2 F hf
    rw [mem_singleton.mp he] at hs
    exact (Finset.subset_singleton_iff.mp hs).resolve_left (nonempty_iff_ne_empty.mp hn)
  have hs : G = {{v}} := by
    ext F
    rw [mem_singleton]
    refine ⟨hh F,fun h => ?_⟩
    obtain ⟨E,he,-⟩ := hg.1 {v} (mem_singleton_self _)
    rwa [h,←hh E he]
  simp [hs,price]

theorem tight (v : V) (hg : Covers G {{v}}) (p b : ℝ) :
    (Real.log (1+b) - Real.log (1+p)) * price (fun _ => p) G =
      p * (Real.log (ordinary {{v}} b) - Real.log (ordinary {{v}} p)) := by
  have h : hull ({{v}} : Graph V) = {∅,{v}} := by
    ext X
    rw [in_hull,mem_insert,mem_singleton]
    constructor
    · intro h'
      rcases X.eq_empty_or_nonempty with hh|⟨u,hu⟩
      · exact Or.inl hh
      obtain ⟨E,he,_,he'⟩ := h' u hu
      rw [mem_singleton.mp he] at he'
      refine Or.inr (Subset.antisymm ?_ he')
      intro w hw
      obtain ⟨F,hf,hw',-⟩ := h' w hw
      rwa [←mem_singleton.mp hf]
    rintro (rfl|rfl) <;> simp
  rw [singleton_price v hg]
  simp [ordinary,h,mul_comm]


end Growth
end
end Flagship.Containers.Fragments
