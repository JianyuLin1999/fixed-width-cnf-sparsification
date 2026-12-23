import DegreeSizes

/-!
# Terminal test for a container with few residual long edges
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Decision
variable {V : Type*} [DecidableEq V] {H G L : Graph V} {W B X S E T C A : Finset V}
variable {P : Finset V → Prop} {q a b δ K D : ℝ} {m : ℕ}

/-- A failure of the local target is detected either by short edges
or by the number of long edges inside one restriction. -/
theorem done_of_few (hq : 0 < q) (hu : q ≤ 1)
    (hs : Ready (smallAt H S m) q (3*δ/4) S C)
    (hc : ∀ B ⊆ C \ S, 4*q^m*(induced (largeAt H S m) (S ∪ B)).card ≤ δ*B.card) :
    Ready H q δ S C := by
  intro B hb
  obtain ⟨G,hg,hp⟩ := hs B hb
  let L := residual (largeAt H S m) S B
  have he : ∀ E ∈ L, m < E.card := large_size H S B m
  have hn : ∀ E ∈ L, E.Nonempty := fun E hm =>
    card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (he E hm))
  rw [parts H S B m]
  refine ⟨_,Shadow.covers_joint hg (own_cover hn),?_⟩
  have hd : L.card ≤ (induced (largeAt H S m) (S ∪ B)).card := card_image_le
  have hq' := (large_cost hq.le hu he).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity))
  have hsum : bill q (G ∪ L) ≤ bill q G + bill q L := subadd (fun _ => hq.le) _ _
  change bill q G ≤ _ at hp
  refine hsum.trans ?_
  linarith only [hp,hq',mul_le_mul_of_nonneg_right (hc B hb) hq.le]

theorem local_short (hm : 0 < m) (hq : 0 < q) (hd : δ < 4) (H : Graph V)
    (S C : Finset V) :
    LocalMaps (residual (smallAt H S m) S (C \ S)) (C \ S) q (3*δ/4) (3*m*q) 3 := by
  refine Decision.from_intensity (by positivity : 0 < 3*(m:ℝ)) hq
    (by norm_num : (0:ℝ) < 3) (by linarith) ?_ (small_size H S _ m) _
  intro W A hr
  have ht : 0 < 3*(m:ℝ)*q := by positivity
  obtain ⟨G,hg,h⟩ := short (H:=A) (W:=W) hr hm hq le_rfl
  refine ⟨G,hg,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  change 3*(m:ℝ)*bill q G ≤ 3*loss (odds (3*m*q)) A W
  exact le_of_mul_le_mul_left (by linarith only [h]) hq

end
end Flagship.Containers.Routing.Degree
