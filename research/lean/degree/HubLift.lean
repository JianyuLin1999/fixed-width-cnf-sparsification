import HubTest

/-!
# Inheriting a price bound at fixed rank, intensity and price with one additive cost
-/
namespace Flagship.Containers.Routing.Hub
open Finset Function Fragments
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {H A G : Graph V} {W U E S T B : Finset V}
variable {m r l : ℕ} {a q c x κ : ℝ}

variable [Fintype V]

theorem pay_uniform (ht : Sparse.{u} r l q a c) (ha : 0 ≤ a) (hq : 0 < q)
    (hr : 2 ≤ r) (hb : Based H W) (he : ∀ E ∈ H, E.card = r)
    (hh : Heavy q x H) (v : V) :
    c*x ≤ loss (odds a) H W + a := by
  let i : Fin (l * H.card + 1) := 0
  have hw : ranked H W r := fun E hE => ⟨(hb E hE).1,(hb E hE).2,(he E hE).le⟩
  have hs : l * (sheet i H).card ≤ Fintype.card (V × Fin (l*H.card+1)) := by
    rw [Fintype.card_prod,Fintype.card_fin,sheet,card_image_of_injective _ (line_inj i)]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨v⟩))
  have hr' : ∀ E ∈ sheet i H, E.card = r := by
    intro E hE
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hE
    exact (count_copy _ _).trans (he F hF)
  rw [←sheet_loss i (odds a) H W]
  exact pay_center ht ha hq hr (sheet_rank hw i).base hr' hs (sheet_heavy i hq.le hh) (v,i)

theorem pay_rank (ht : Sparse.{u} r l q a c) (ha : 0 ≤ a) (hq : 0 < q)
    (hr : 2 ≤ r) (hb : ranked H W r) (hh : Heavy q x H) (v : V) :
    c*x ≤ loss (odds a) H W + a := by
  have hp : 0 < (min q 1)^r := by positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (x / (min q 1)^r)
  obtain ⟨A,hA,he,hc,hl⟩ := extend ha hq hb hh v ((div_lt_iff₀ hp).mp hm).le
  have z : Rows V r m := ((v,0),0)
  exact (pay_uniform ht ha hq hr hA he hc z).trans (add_le_add hl le_rfl)

end
end Flagship.Containers.Routing.Hub
