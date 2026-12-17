import ExchangePoints

/-!
# A simultaneous assignment bound for every induced sample
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {C' : Finset V} {P : Finset V → Prop} {f : V → ℕ}
         {ι : Type*} {D : Finset ι} {L : ι → Finset V} {Q : ι → Finset V → Prop}
         {b₀ : ℕ}

theorem local_card (h : LocalSystem H W D L Q b₀) (hb : Based H W)
    (f : V → ℕ) (hx : X ⊆ W) :
    (seen W (assignLocal H D L Q f) X).card ≤ b₀ * clean H X := by
  obtain ⟨I,hl,he⟩ := clean_exists hb X
  let Z := I ∩ X
  have hz : Z ⊆ X := inter_subset_right
  have hq := (h.iff_legal Z (hz.trans hx)).mp (hl.mono inter_subset_left)
  have hz' : X \ Z = X \ I := by ext; simp only [Z,mem_sdiff,mem_inter]; tauto
  calc
    _ ≤ _ := card_le_card (struck_union H W X D L Q f)
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ i ∈ D, ((X \ Z) ∩ L i).card :=
      sum_le_sum fun i hi => charge_local (h.system i hi) f hz (hq i hi)
    _ ≤ b₀ * (X \ Z).card := load_sum h.load _
    _ = _ := by rw [hz',he]

theorem local_assignment [Fintype V] (h : LocalSystem H W D L Q b₀) (hb : Based H W) :
    ∃ J, Points W H J ∧ ∀ X ⊆ W, (seen W J X).card ≤ b₀ * clean H X := by
  let f : V → ℕ := fun v => ((Fintype.equivFin V) v).val
  have hf : Injective f := fun _ _ he => (Fintype.equivFin V).injective (Fin.ext he)
  exact ⟨_,local_points h hb hf,fun _ hx => local_card h hb f hx⟩

theorem local_price [Fintype V] (h : LocalSystem H W D L Q b₀)
    (hk : 0 < k) (hr : ranked H W r) (hk' : r ≤ 2 ^ k) (hq : 0 ≤ q)
    (ha : 4096 * k * q ≤ a) :
    ∃ G, Covers G H ∧ chance k * chance a * bill q G ≤ q * (b₀ * law W a (edits H)) := by
  have hb : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  obtain ⟨J,hj,hs⟩ := local_assignment h hb
  obtain ⟨G,hg,hu⟩ := point_cover hk hr hk' hq ha hj
  refine ⟨G,hg,hu.trans (mul_le_mul_of_nonneg_left ?_ hq)⟩
  rw [←law_scale]
  apply law_mono (le_trans (by positivity) ha)
  intro X hx
  unfold edits
  exact_mod_cast (hs X hx)



end
end Flagship.Containers.Routing
