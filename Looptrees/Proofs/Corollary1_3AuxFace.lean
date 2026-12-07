module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import BGW.Looptrees.CycleDist

/-!
# Corollary 1.3, auxiliary: the per-face estimate along a geodesic

An abstract counting lemma used to compare the graph distance of a dissection with the distance
of the looptree of its dual tree. A face of the dissection is described by its corners (with
their indices `ι` on a cycle of length `K`) and by a position function `pos` on the vertices.
Along a geodesic, the cycle distance between the positions of the two ends is at most the number
of steps of the geodesic joining two corners, plus one.
-/

@[expose] public section

open BGW.Looptrees

namespace Looptrees.Proofs.Corollary1_3

theorem cycleDist_adjust {K x y a b : ℕ} (hx : x < K) (hy : y < K)
    (ha : a = x ∨ a = (x + 1) % K) (hb : b = y ∨ b = (y + 1) % K) :
    cycleDist K a b ≤ cycleDist K x y + 1 := by
  have h1 : ∀ z, z < K → (z + 1) % K = if z + 1 < K then z + 1 else 0 := by
    intro z hz
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : z + 1 = K := by omega
      rw [this, Nat.mod_self]
  rw [h1 x hx] at ha
  rw [h1 y hy] at hb
  simp only [cycleDist, Nat.dist]
  split_ifs at ha hb <;> omega

variable {V : Type*} {G : SimpleGraph V}

/-- The per-face estimate along a geodesic `p 0, …, p m`: if the corners and the position
function satisfy the local compatibility conditions `H1`–`H5`, the cycle distance between the
positions of `p 0` and `p m` is at most the number of steps between two corners, plus one. -/
theorem face_estimate (p : ℕ → V) (m : ℕ)
    (hadj : ∀ i < m, G.Adj (p i) (p (i + 1)))
    (hgeo : ∀ i j, i ≤ j → j ≤ m → G.dist (p i) (p j) = j - i)
    (K : ℕ) (corner : V → Prop) [DecidablePred corner] (ι pos : V → ℕ)
    (hι : ∀ c, corner c → ι c < K)
    (H1 : ∀ a a', G.Adj a a' → ¬corner a → ¬corner a' → pos a = pos a')
    (H2 : ∀ a c, G.Adj a c → ¬corner a → corner c → pos a = ι c ∨ pos a = (ι c + 1) % K)
    (H3 : ∀ a a' c c', ¬corner a → ¬corner a' → pos a = pos a' → G.Adj a c → G.Adj a' c' →
      corner c → corner c' → c ≠ c' → G.Adj c c')
    (H4 : ∀ c c', corner c → corner c' → G.Adj c c' → cycleDist K (ι c) (ι c') ≤ 1)
    (H5 : ∀ c, corner c → pos c = (ι c + 1) % K) :
    cycleDist K (pos (p 0)) (pos (p m)) ≤
      ((Finset.range m).filter (fun i => corner (p i) ∧ corner (p (i + 1)))).card + 1 := by
  classical
  -- constancy of `pos` along runs of non-corners
  have run : ∀ a b, a ≤ b → b ≤ m → (∀ i, a ≤ i → i ≤ b → ¬corner (p i)) →
      pos (p a) = pos (p b) := by
    intro a b hab hbm hnc
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      rw [ih (by omega) (fun i h1 h2 => hnc i h1 (by omega))]
      exact H1 _ _ (hadj b (by omega)) (hnc b hab (by omega)) (hnc (b + 1) (by omega) le_rfl)
  by_cases hex : ∃ i, i ≤ m ∧ corner (p i)
  · let s := Nat.find hex
    have hs : s ≤ m ∧ corner (p s) := Nat.find_spec hex
    have hs_min : ∀ i < s, ¬corner (p i) := fun i hi h =>
      Nat.find_min hex hi ⟨by omega, h⟩
    let t := Nat.findGreatest (fun i => corner (p i)) m
    have ht : corner (p t) := Nat.findGreatest_spec (P := fun i => corner (p i)) hs.1 hs.2
    have htm : t ≤ m := Nat.findGreatest_le m
    have hst : s ≤ t := Nat.le_findGreatest hs.1 hs.2
    have ht_max : ∀ i, t < i → i ≤ m → ¬corner (p i) := fun i h1 h2 =>
      Nat.findGreatest_is_greatest h1 h2
    -- start adjustment
    have hstart : pos (p 0) = ι (p s) ∨ pos (p 0) = (ι (p s) + 1) % K := by
      rcases Nat.eq_zero_or_pos s with h0 | hpos'
      · rw [h0] at hs ⊢
        exact Or.inr (H5 _ hs.2)
      · have hrun := run 0 (s - 1) (by omega) (by omega)
          (fun i _ h2 => hs_min i (by omega))
        rw [hrun]
        have hadj' := hadj (s - 1) (by omega)
        rw [show s - 1 + 1 = s by omega] at hadj'
        exact H2 _ _ hadj' (hs_min _ (by omega)) hs.2
    have hend : pos (p m) = ι (p t) ∨ pos (p m) = (ι (p t) + 1) % K := by
      rcases Nat.eq_or_lt_of_le htm with h0 | hlt
      · rw [← h0]
        exact Or.inr (H5 _ ht)
      · have hrun := run (t + 1) m (by omega) le_rfl
          (fun i h1 h2 => ht_max i (by omega) h2)
        rw [← hrun]
        exact H2 _ _ (hadj t hlt).symm (ht_max _ (by omega) (by omega)) ht
    -- no gap between `s` and `t`
    have nogap : ∀ i, s ≤ i → i ≤ t → corner (p i) := by
      intro j hsj hjt
      by_contra hj
      have hsj' : s < j := lt_of_le_of_ne hsj (fun h => hj (h ▸ hs.2))
      have hjt' : j < t := lt_of_le_of_ne hjt (fun h => hj (h ▸ ht))
      let j₁ := Nat.findGreatest (fun i => corner (p i)) j
      have hj₁ : corner (p j₁) := Nat.findGreatest_spec (P := fun i => corner (p i)) hsj hs.2
      have hj₁le : j₁ ≤ j := Nat.findGreatest_le j
      have hj₁lt : j₁ < j := lt_of_le_of_ne hj₁le (fun h => hj (h ▸ hj₁))
      have hj₁max : ∀ i, j₁ < i → i ≤ j → ¬corner (p i) := fun i h1 h2 =>
        Nat.findGreatest_is_greatest h1 h2
      have hex₂ : ∃ i, j < i ∧ corner (p i) := ⟨t, hjt', ht⟩
      let j₂ := Nat.find hex₂
      have hj₂ : j < j₂ ∧ corner (p j₂) := Nat.find_spec hex₂
      have hj₂min : ∀ i, j < i → i < j₂ → ¬corner (p i) := fun i h1 h2 h =>
        Nat.find_min hex₂ h2 ⟨h1, h⟩
      have hj₂m : j₂ ≤ m := by
        by_contra h
        exact Nat.find_min hex₂ (show t < j₂ by omega) ⟨hjt', ht⟩
      have hnc : ∀ i, j₁ < i → i < j₂ → ¬corner (p i) := by
        intro i h1 h2
        rcases le_or_gt i j with h | h
        · exact hj₁max i h1 h
        · exact hj₂min i h h2
      have hrun := run (j₁ + 1) (j₂ - 1) (by omega) (by omega)
        (fun i h1 h2 => hnc i (by omega) (by omega))
      have ha1 : G.Adj (p (j₁ + 1)) (p j₁) := (hadj j₁ (by omega)).symm
      have ha2 : G.Adj (p (j₂ - 1)) (p j₂) := by
        have := hadj (j₂ - 1) (by omega)
        rwa [show j₂ - 1 + 1 = j₂ by omega] at this
      have hd := hgeo j₁ j₂ (by omega) hj₂m
      have hne : p j₁ ≠ p j₂ := by
        intro h
        rw [h, SimpleGraph.dist_self] at hd
        omega
      have hc := H3 _ _ _ _ (hnc _ (by omega) (by omega)) (hnc _ (by omega) (by omega))
        hrun ha1 ha2 hj₁ hj₂.2 hne
      have := SimpleGraph.dist_eq_one_iff_adj.mpr hc
      omega
    -- corner walk
    have walk : ∀ i, s ≤ i → i ≤ t → cycleDist K (ι (p s)) (ι (p i)) ≤ i - s := by
      intro i hsi hit
      induction i, hsi using Nat.le_induction with
      | base => simp [cycleDist_self]
      | succ i hsi ih =>
        have h1 := ih (by omega)
        have hci := nogap i hsi (by omega)
        have hci1 := nogap (i + 1) (by omega) hit
        have h2 := H4 _ _ hci hci1 (hadj i (by omega))
        have htri := cycleDist_triangle (m := K) ⟨ι (p s), hι _ hs.2⟩ ⟨ι (p i), hι _ hci⟩
          ⟨ι (p (i + 1)), hι _ hci1⟩
        simp only at htri
        omega
    have hcard : t - s ≤ ((Finset.range m).filter
        (fun i => corner (p i) ∧ corner (p (i + 1)))).card := by
      have hsub : Finset.Ico s t ⊆ (Finset.range m).filter
          (fun i => corner (p i) ∧ corner (p (i + 1))) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, nogap i hi.1 (by omega), nogap (i + 1) (by omega) (by omega)⟩
      simpa using Finset.card_le_card hsub
    have hw := walk t hst le_rfl
    have hadjust := cycleDist_adjust (hι _ hs.2) (hι _ ht) hstart hend
    omega
  · simp only [not_exists, not_and] at hex
    have hrun := run 0 m (Nat.zero_le _) le_rfl (fun i _ h2 => hex i h2)
    rw [hrun, cycleDist_self]
    omega

end Looptrees.Proofs.Corollary1_3
