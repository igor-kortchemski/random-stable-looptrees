module

public import Looptrees.Proofs.Corollary1_3AuxGeom
public import BGW.Combinatorics.Dissection.DualTreeAux15

/-!
# Corollary 1.3, auxiliary: a dissection is close to the looptree of its dual tree

For a dissection `D` of the `(n+1)`-gon (`n ≥ 2`) with dual tree `τ` of height `H`, the
Gromov–Hausdorff distance between `c · D` and `c · Loop′(τ)` is at most `c (3 H + 1)`
(`dist_dissectionGH_le`); the paper states `d_GH(D, Loop(τ)) ≤ H + 2`, any bound `O(H)` suffices.

The correspondence sends the polygon vertex with cut coordinate `x` to the leaf of `τ` dual to the
side starting at `x` (the root for the last coordinate). Then
* `dist_le_loop`: a walk in `Loop′` lifts to a walk in `D` one step longer, since adjacent points
  of `Loop′` are edges of `D` sharing an endpoint;
* `loop_le_dist`: conversely `d_{Loop′} ≤ d_D + 4 H`, from the distance formula of `Loop′`
  (`dist_loopPrime_eq_sum`), the per-face estimate along a geodesic of `D` (`face_bound`), and a
  double counting of the steps of the geodesic joining two corners of a face;
* `exists_near`: every point of `Loop′` is within `H` of a leaf (follow first children).
-/

@[expose] public section

open BGW BGW.Looptrees BGW.Combinatorics.Dissection BGW.Combinatorics.Dissection.Internal

namespace Looptrees.Proofs.Corollary1_3

variable {n : ℕ} {D : PolygonDissection n}

/-! ### Geodesics as sequences -/

theorem geodesic_getVert {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (W : G.Walk u v) (hW : W.length = G.dist u v) :
    ∀ i j, i ≤ j → j ≤ W.length → G.dist (W.getVert i) (W.getVert j) = j - i := by
  have hle : ∀ i j, i ≤ j → j ≤ W.length → G.dist (W.getVert i) (W.getVert j) ≤ j - i := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have h1 := ih (by omega)
      have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr (W.adj_getVert_succ (by omega : j < W.length))
      have h3 := hG.dist_triangle (u := W.getVert i) (v := W.getVert j) (w := W.getVert (j + 1))
      omega
  intro i j hij hj
  refine le_antisymm (hle i j hij hj) ?_
  have h1 := hle 0 i (Nat.zero_le _) (by omega)
  have h2 := hle j W.length hj le_rfl
  have h3 := hG.dist_triangle (u := W.getVert 0) (v := W.getVert i) (w := W.getVert j)
  have h4 := hG.dist_triangle (u := W.getVert 0) (v := W.getVert j) (w := W.getVert W.length)
  rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at h4
  rw [SimpleGraph.Walk.getVert_zero] at h1 h3
  rw [SimpleGraph.Walk.getVert_length] at h2
  omega

/-! ### The looptree of the dual tree -/

variable (hn : 2 ≤ n)

/-- The point of `Loop′` of the dual tree attached to a span. -/
noncomputable def lp (Q : Span D) : LoopPrimePoint (spanTree (top hn D)) := ⟨addr hn Q⟩

/-- Endpoints of a span, in cut coordinates. -/
def IsEnd (Q : Span D) (e : Fin (n + 1)) : Prop := e = lo Q ∨ e = hi Q

theorem isEnd_psi (x : Fin (n + 1)) : IsEnd (psi (D := D) hn x) x := by
  unfold psi
  split_ifs with h
  · left; rfl
  · right
    apply Fin.ext
    simp only [top, Internal.hi]
    simp only [Fin.val_last]
    have := x.isLt
    omega

theorem ends_walk {Q : Span D} {e e' : Fin (n + 1)} (he : IsEnd Q e) (he' : IsEnd Q e') :
    ∃ W : (dissectionGraph D).Walk (cutVertex e) (cutVertex e'), W.length ≤ 1 := by
  by_cases h : e = e'
  · subst h; exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact (h rfl).elim
    · exact ⟨SimpleGraph.Walk.cons (span_adj Q) SimpleGraph.Walk.nil, by simp⟩
    · exact ⟨SimpleGraph.Walk.cons (span_adj Q).symm SimpleGraph.Walk.nil, by simp⟩
    · exact (h rfl).elim

theorem span_lp (Q : Span D) : topVertexEquiv hn D (lp hn Q).val = Q :=
  (topVertexEquiv hn D).apply_symm_apply Q

theorem lp_val (u : LoopPrimePoint (spanTree (top hn D))) :
    lp hn (topVertexEquiv hn D u.val) = u := by
  cases u with
  | mk v => exact congrArg LoopPrimePoint.mk (addr_topVertexEquiv hn v)

theorem span_child {u v : (spanTree (top hn D)).Vertex} {i : ℕ} (h : v.1 = u.1 ++ [i]) :
    ∃ hi : i < (kids (topVertexEquiv hn D u)).length,
      topVertexEquiv hn D v = (kids (topVertexEquiv hn D u))[i] := by
  have h' := (topVertexEquiv_child hn D u v i).mp h
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h'
  exact ⟨hi, he.symm⟩

theorem childCount_vertex (u : (spanTree (top hn D)).Vertex) :
    childCount (spanTree (top hn D)) u.1 = (kids (topVertexEquiv hn D u)).length := by
  have := childCount_addr hn (topVertexEquiv hn D u)
  rwa [addr_topVertexEquiv] at this

/-- Adjacent points of `Loop′` are spans sharing an endpoint. -/
theorem share_end {u v : LoopPrimePoint (spanTree (top hn D))}
    (h : (loopPrimeGraph (spanTree (top hn D))).Adj u v) :
    ∃ s, IsEnd (topVertexEquiv hn D u.val) s ∧ IsEnd (topVertexEquiv hn D v.val) s := by
  -- the three generating relations, for an ordered pair
  have key : ∀ x y : LoopPrimePoint (spanTree (top hn D)),
      ((∃ p a, x.val.1 = p ++ [a] ∧ y.val.1 = p ++ [a + 1]) ∨
        y.val.1 = x.val.1 ++ [0] ∨
        (0 < childCount (spanTree (top hn D)) x.val.1 ∧
          y.val.1 = x.val.1 ++ [childCount (spanTree (top hn D)) x.val.1 - 1])) →
      ∃ s, IsEnd (topVertexEquiv hn D x.val) s ∧ IsEnd (topVertexEquiv hn D y.val) s := by
    intro x y hr
    rcases hr with ⟨p, a, hx, hy⟩ | hfirst | ⟨hk, hlast⟩
    · have hpv : (spanTree (top hn D)).IsVertex p := by
        have := x.val.2; rw [hx] at this; exact this.prefix
      let w : (spanTree (top hn D)).Vertex := ⟨p, hpv⟩
      obtain ⟨ha, hxe⟩ := span_child hn (u := w) (v := x.val) hx
      obtain ⟨ha1, hye⟩ := span_child hn (u := w) (v := y.val) hy
      have hP := width_one_lt_of_mem_kids (List.getElem_mem ha)
      have k1 := cN_kid _ hP a ha
      have k2 := cN_kid _ hP (a + 1) ha1
      refine ⟨hi (topVertexEquiv hn D x.val), Or.inr rfl, Or.inl ?_⟩
      rw [hxe, hye]
      exact Fin.ext (k1.2.trans k2.1.symm)
    · obtain ⟨h0, hye⟩ := span_child hn (u := x.val) (v := y.val) hfirst
      have hP := width_one_lt_of_mem_kids (List.getElem_mem h0)
      have k1 := cN_kid _ hP 0 h0
      refine ⟨lo (topVertexEquiv hn D x.val), Or.inl rfl, Or.inl ?_⟩
      rw [hye]
      exact Fin.ext (k1.1.trans (cN_zero _ hP)).symm
    · obtain ⟨h0, hye⟩ := span_child hn (u := x.val) (v := y.val) hlast
      have hP := width_one_lt_of_mem_kids (List.getElem_mem h0)
      have hcc := childCount_vertex hn x.val
      have k1 := cN_kid _ hP _ h0
      refine ⟨hi (topVertexEquiv hn D x.val), Or.inr rfl, Or.inr ?_⟩
      rw [hye]
      apply Fin.ext
      rw [k1.2, show childCount (spanTree (top hn D)) x.val.1 - 1 + 1 =
        (kids (topVertexEquiv hn D x.val)).length by omega, cN_last]
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h' | h'
  · exact key u v h'
  · obtain ⟨s, h1, h2⟩ := key v u h'
    exact ⟨s, h2, h1⟩

/-- A walk in `Loop′` lifts to a walk in the dissection, one step longer. -/
theorem walk_lift {u v : LoopPrimePoint (spanTree (top hn D))}
    (W : (loopPrimeGraph (spanTree (top hn D))).Walk u v) :
    ∀ e e', IsEnd (topVertexEquiv hn D u.val) e → IsEnd (topVertexEquiv hn D v.val) e' →
      ∃ W' : (dissectionGraph D).Walk (cutVertex e) (cutVertex e'), W'.length ≤ W.length + 1 := by
  induction W with
  | nil =>
    intro e e' he he'
    obtain ⟨W', hW'⟩ := ends_walk he he'
    exact ⟨W', by simp; omega⟩
  | cons h W ih =>
    intro e e' he he'
    obtain ⟨s, hs1, hs2⟩ := share_end hn h
    obtain ⟨W₁, hW₁⟩ := ends_walk he hs1
    obtain ⟨W₂, hW₂⟩ := ih s e' hs2 he'
    refine ⟨W₁.append W₂, ?_⟩
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
    omega

include hn in
/-- The graph of a dissection is connected. -/
theorem dissection_connected : (dissectionGraph D).Connected := by
  have : Nonempty (Fin (n + 1)) := ⟨0⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨W⟩ := (loopPrimeGraph_connected (spanTree (top hn D))).preconnected
    (lp hn (psi hn (u - 1))) (lp hn (psi hn (v - 1)))
  obtain ⟨W', _⟩ := walk_lift hn W (u - 1) (v - 1)
    (by rw [span_lp]; exact isEnd_psi hn _) (by rw [span_lp]; exact isEnd_psi hn _)
  rw [cutVertex_sub_one, cutVertex_sub_one] at W'
  exact ⟨W'⟩

theorem dist_le_loop (x y : Fin (n + 1)) :
    (dissectionGraph D).dist (cutVertex x) (cutVertex y) ≤
      (loopPrimeGraph (spanTree (top hn D))).dist (lp hn (psi hn x)) (lp hn (psi hn y)) + 1 := by
  obtain ⟨W, hW⟩ := (loopPrimeGraph_connected (spanTree (top hn D))).exists_walk_length_eq_dist
    (lp hn (psi hn x)) (lp hn (psi hn y))
  obtain ⟨W', hW'⟩ := walk_lift hn W x y
    (by rw [span_lp]; exact isEnd_psi hn _) (by rw [span_lp]; exact isEnd_psi hn _)
  exact (SimpleGraph.dist_le W').trans (hW ▸ hW')

/-! ### The lower bound -/

theorem cycleDist_one (a b : ℕ) : cycleDist 1 a b = 0 := by
  simp only [cycleDist, Nat.dist]; omega

theorem kids_length_of_not_internal {Q : Span D} (h : ¬1 < width Q) : (kids Q).length = 0 := by
  have h1 : width Q = 1 := by
    have := Fin.lt_def.mp (span_lo_lt_hi Q)
    unfold width at h ⊢
    omega
  rw [kids_eq_nil_of_width_eq_one h1]
  rfl

theorem width_le_n (Q : Span D) : width Q ≤ n := by
  have := (hi Q).isLt
  unfold width
  omega

include hn in
theorem parent_unique {R Q Q' : Span D} (h : R ∈ kids Q) (h' : R ∈ kids Q') : Q = Q' := by
  have hR : R ≠ top hn D := by
    intro hRt
    have h1 := kid_width_lt h
    have h2 := width_le_n Q
    rw [hRt, width_top] at h1
    omega
  obtain ⟨P, _, hP⟩ := existsUnique_parent hn D R hR
  exact (hP Q h).trans (hP Q' h').symm

open Classical in
/-- The faces whose cycle carries a nonzero position of a given leaf are strict ancestors of
that leaf: there are at most `H` of them. -/
theorem card_posC_ne_zero (x : Fin (n + 1)) :
    (Finset.univ.filter (fun Q : Span D => posC (hn := hn) Q x ≠ 0)).card ≤
      (spanTree (top hn D)).treeHeight := by
  classical
  set u := (addr hn (psi (D := D) hn x)).1 with hu
  have hL : u.length ≤ (spanTree (top hn D)).treeHeight :=
    PlaneTree.vertex_length_le_treeHeight (addr hn (psi (D := D) hn x)).2
  have hmem : ∀ Q ∈ Finset.univ.filter (fun Q : Span D => posC (hn := hn) Q x ≠ 0),
      (addr hn Q).1 <+: u ∧ (addr hn Q).1.length < u.length := by
    intro Q hQ
    have hQ' := (Finset.mem_filter.mp hQ).2
    simp only [posC, cyclePosition] at hQ'
    split_ifs at hQ' with hpre
    · refine ⟨hpre, ?_⟩
      by_contra hlen
      have hle : u.length ≤ (addr hn Q).1.length := by omega
      rw [hu] at hle
      rw [List.getElem?_eq_none hle] at hQ'
      simp at hQ'
    · exact (hQ' rfl).elim
  refine (Finset.card_le_card_of_injOn (fun Q => (addr hn Q).1.length)
    (t := Finset.range u.length) ?_ ?_).trans (by simpa using hL)
  · intro Q hQ
    simpa using (hmem Q hQ).2
  · intro Q hQ Q' hQ' heq
    have h1 := (hmem Q hQ).1
    have h2 := (hmem Q' hQ').1
    have heq' : (addr hn Q).1.length = (addr hn Q').1.length := heq
    have hp := List.prefix_of_prefix_length_le h1 h2 heq'.le
    exact addr_injective hn (Subtype.ext (hp.eq_of_length heq'))

open Classical in
/-- Indicator that step `i` of a sequence joins two corners of the face of `Q`. -/
noncomputable def ecount (p : ℕ → Fin (n + 1)) (Q : Span D) (i : ℕ) : ℕ :=
  if h : 1 < width Q then
    (if IsCornerCut Q h (p i - 1) ∧ IsCornerCut Q h (p (i + 1) - 1) then 1 else 0)
  else 0

/-- The distance in `Loop′` is at most the distance in the dissection plus `4 H`. -/
theorem loop_le_dist (x y : Fin (n + 1)) :
    (loopPrimeGraph (spanTree (top hn D))).dist (lp hn (psi hn x)) (lp hn (psi hn y)) ≤
      (dissectionGraph D).dist (cutVertex x) (cutVertex y) +
        4 * (spanTree (top hn D)).treeHeight := by
  classical
  have hG := dissection_connected (D := D) hn
  obtain ⟨W, hW⟩ := hG.exists_walk_length_eq_dist (cutVertex x) (cutVertex y)
  set m := W.length with hm
  set p : ℕ → Fin (n + 1) := fun i => W.getVert i with hp
  have hadj : ∀ i < m, (dissectionGraph D).Adj (p i) (p (i + 1)) :=
    fun i hi => W.adj_getVert_succ hi
  have hgeo := geodesic_getVert hG W hW
  have hp0 : p 0 - 1 = x := by
    show W.getVert 0 - 1 = x
    rw [SimpleGraph.Walk.getVert_zero]
    exact add_sub_cancel_right x 1
  have hpm : p m - 1 = y := by
    show W.getVert W.length - 1 = y
    rw [SimpleGraph.Walk.getVert_length]
    exact add_sub_cancel_right y 1
  have pinj : ∀ a b, a ≤ m → b ≤ m → p a = p b → a = b := by
    intro a b ha hb h
    rcases le_total a b with hab | hab
    · have := hgeo a b hab hb
      simp only [hp] at h
      rw [h, SimpleGraph.dist_self] at this
      omega
    · have := hgeo b a hab ha
      simp only [hp] at h
      rw [h, SimpleGraph.dist_self] at this
      omega
  have adjc : ∀ i < m,
      (dissectionGraph D).Adj (cutVertex (p i - 1)) (cutVertex (p (i + 1) - 1)) := by
    intro i hi
    rw [cutVertex_sub_one, cutVertex_sub_one]
    exact hadj i hi
  -- the span of each step
  let R : ℕ → Span D := fun i =>
    if h : i < m then Classical.choose (adj_cut_iff.mp (adjc i h)) else top hn D
  have hR : ∀ i < m, (lo (R i) = p i - 1 ∧ hi (R i) = p (i + 1) - 1) ∨
      (lo (R i) = p (i + 1) - 1 ∧ hi (R i) = p i - 1) := by
    intro i hi
    simp only [R, dite_eq_left hi]
    exact Classical.choose_spec (adj_cut_iff.mp (adjc i hi))
  have Rinj : ∀ a b, a < m → b < m → R a = R b → a = b := by
    intro a b ha hb h
    have e1 : ∀ {u v : Fin (n + 1)}, u - 1 = v - 1 → u = v := fun h => sub_left_inj.mp h
    rcases hR a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hR b hb with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact pinj a b (by omega) (by omega) (e1 (h1.symm.trans (h ▸ h3)))
    · have := pinj a (b + 1) (by omega) (by omega) (e1 (h1.symm.trans (h ▸ h3)))
      have := pinj (a + 1) b (by omega) (by omega) (e1 (h2.symm.trans (h ▸ h4)))
      omega
    · have := pinj (a + 1) b (by omega) (by omega) (e1 (h1.symm.trans (h ▸ h3)))
      have := pinj a (b + 1) (by omega) (by omega) (e1 (h2.symm.trans (h ▸ h4)))
      omega
    · exact pinj (a + 1) (b + 1) (by omega) (by omega) (e1 (h1.symm.trans (h ▸ h3))) |>
        fun h => by omega
  -- reindex the sum over spans
  rw [dist_loopPrime_eq_sum]
  have hsum : ∑ w : (spanTree (top hn D)).Vertex,
      cycleDist (childCount (spanTree (top hn D)) w.1 + 1)
        (cyclePosition w.1 (lp hn (psi (D := D) hn x)).val.1)
        (cyclePosition w.1 (lp hn (psi (D := D) hn y)).val.1) =
      ∑ Q : Span D, cycleDist ((kids Q).length + 1) (posC (hn := hn) Q x)
        (posC (hn := hn) Q y) := by
    refine Fintype.sum_equiv (topVertexEquiv hn D) _ _ (fun w => ?_)
    rw [childCount_vertex]
    simp only [posC, addr_topVertexEquiv]
    rfl
  rw [hsum]
  set A := Finset.univ.filter
    (fun Q : Span D => posC (hn := hn) Q x ≠ 0 ∨ posC (hn := hn) Q y ≠ 0) with hA
  -- per-face bound
  have hterm : ∀ Q : Span D, cycleDist ((kids Q).length + 1) (posC (hn := hn) Q x)
      (posC (hn := hn) Q y) ≤ (∑ i ∈ Finset.range m, ecount p Q i) + 1 := by
    intro Q
    by_cases hQ : 1 < width Q
    · have hf := face_bound (hn := hn) Q hQ p m hadj hgeo
      rw [hp0, hpm] at hf
      refine hf.trans (le_of_eq ?_)
      congr 1
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [ecount, dite_eq_left hQ]
    · rw [kids_length_of_not_internal hQ, cycleDist_one]
      omega
  have hzero : ∀ Q ∉ A, cycleDist ((kids Q).length + 1) (posC (hn := hn) Q x)
      (posC (hn := hn) Q y) = 0 := by
    intro Q hQ
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hQ
    rw [hQ.1, hQ.2, cycleDist_self]
  have step1 : ∑ Q : Span D, cycleDist ((kids Q).length + 1) (posC (hn := hn) Q x)
      (posC (hn := hn) Q y) ≤ ∑ Q ∈ A, ((∑ i ∈ Finset.range m, ecount p Q i) + 1) := by
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun Q _ hQ => hzero Q hQ)]
    exact Finset.sum_le_sum (fun Q _ => hterm Q)
  -- double counting
  have hcount : ∀ i ∈ Finset.range m, ∑ Q ∈ A, ecount p Q i ≤
      1 + (if R i ∈ A then 1 else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hle1 : ∀ Q : Span D, ecount p Q i ≤ 1 := by
      intro Q; unfold ecount; split_ifs <;> omega
    have hsub : A.filter (fun Q => ecount p Q i ≠ 0) ⊆
        A.filter (fun Q => Q = R i) ∪ Finset.univ.filter (fun Q => R i ∈ kids Q) := by
      intro Q hQ
      simp only [Finset.mem_filter] at hQ
      obtain ⟨hQA, hQe⟩ := hQ
      unfold ecount at hQe
      split_ifs at hQe with hw hc
      · obtain ⟨⟨i₁, hi₁, hc₁⟩, ⟨i₂, hi₂, hc₂⟩⟩ := hc
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hR i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases corner_span Q hw (R i) hi₁ hi₂ (by rw [h1]; exact hc₁.symm)
            (by rw [h2]; exact hc₂.symm) with ⟨_, _, he⟩ | ⟨_, hk, he⟩
          · exact Or.inl ⟨hQA, he.symm⟩
          · exact Or.inr (he ▸ List.getElem_mem hk)
        · rcases corner_span Q hw (R i) hi₂ hi₁ (by rw [h1]; exact hc₂.symm)
            (by rw [h2]; exact hc₁.symm) with ⟨_, _, he⟩ | ⟨_, hk, he⟩
          · exact Or.inl ⟨hQA, he.symm⟩
          · exact Or.inr (he ▸ List.getElem_mem hk)
      · exact (hQe rfl).elim
      · exact (hQe rfl).elim
    have hpar : (Finset.univ.filter (fun Q => R i ∈ kids Q)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro Q hQ Q' hQ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ hQ'
      exact parent_unique hn hQ hQ'
    have hself : (A.filter (fun Q => Q = R i)).card ≤ (if R i ∈ A then 1 else 0) := by
      split_ifs with h
      · apply Finset.card_le_one.mpr
        intro Q hQ Q' hQ'
        simp only [Finset.mem_filter] at hQ hQ'
        exact hQ.2.trans hQ'.2.symm
      · apply le_of_eq
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro Q hQ hQR
        exact h (hQR ▸ hQ)
    calc ∑ Q ∈ A, ecount p Q i
        = ∑ Q ∈ A.filter (fun Q => ecount p Q i ≠ 0), ecount p Q i := by
          rw [Finset.sum_filter_ne_zero]
      _ ≤ ∑ Q ∈ A.filter (fun Q => ecount p Q i ≠ 0), 1 :=
          Finset.sum_le_sum (fun Q _ => hle1 Q)
      _ = (A.filter (fun Q => ecount p Q i ≠ 0)).card := by simp
      _ ≤ (A.filter (fun Q => Q = R i) ∪ Finset.univ.filter (fun Q => R i ∈ kids Q)).card :=
          Finset.card_le_card hsub
      _ ≤ (A.filter (fun Q => Q = R i)).card +
            (Finset.univ.filter (fun Q => R i ∈ kids Q)).card := Finset.card_union_le _ _
      _ ≤ 1 + (if R i ∈ A then 1 else 0) := by omega
  have hRA : ∑ i ∈ Finset.range m, (if R i ∈ A then 1 else 0) ≤ A.card := by
    rw [← Finset.card_filter]
    refine Finset.card_le_card_of_injOn R (fun i hi => ?_) (fun a ha b hb h => ?_)
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi
      exact hi.2
    · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      exact Rinj a b ha.1 hb.1 h
  have step2 : ∑ Q ∈ A, (∑ i ∈ Finset.range m, ecount p Q i) ≤ m + A.card := by
    rw [Finset.sum_comm]
    calc ∑ i ∈ Finset.range m, ∑ Q ∈ A, ecount p Q i
        ≤ ∑ i ∈ Finset.range m, (1 + (if R i ∈ A then 1 else 0)) :=
          Finset.sum_le_sum hcount
      _ = m + ∑ i ∈ Finset.range m, (if R i ∈ A then 1 else 0) := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ m + A.card := by omega
  have hAcard : A.card ≤ 2 * (spanTree (top hn D)).treeHeight := by
    have hsub : A ⊆ Finset.univ.filter (fun Q : Span D => posC (hn := hn) Q x ≠ 0) ∪
        Finset.univ.filter (fun Q : Span D => posC (hn := hn) Q y ≠ 0) := by
      intro Q hQ
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hQ
    have h1 := card_posC_ne_zero (D := D) hn x
    have h2 := card_posC_ne_zero (D := D) hn y
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have hsplit : ∑ Q ∈ A, ((∑ i ∈ Finset.range m, ecount p Q i) + 1) =
      (∑ Q ∈ A, (∑ i ∈ Finset.range m, ecount p Q i)) + A.card := by
    rw [Finset.sum_add_distrib]; simp
  rw [← hW]
  omega

/-! ### Every point of `Loop′` is close to the image of a polygon vertex -/

theorem exists_near (Q : Span D) : ∃ x : Fin (n + 1),
    (loopPrimeGraph (spanTree (top hn D))).dist (lp hn Q) (lp hn (psi hn x)) +
      (addr hn Q).1.length ≤ (spanTree (top hn D)).treeHeight := by
  induction hw : width Q using Nat.strong_induction_on generalizing Q with
  | h w ih =>
    by_cases hQ : 1 < width Q
    · have h0 : 0 < (kids Q).length := by have := two_le_kids_length Q hQ; omega
      set K := (kids Q)[0] with hK
      have hKw : width K < w := hw ▸ kid_width_lt (List.getElem_mem h0)
      obtain ⟨x, hx⟩ := ih (width K) hKw K rfl
      have haddr : (addr hn K).1 = (addr hn Q).1 ++ [0] := by
        refine (eq_addr_of_spanAt hn ?_).symm
        rw [spanAt_append, spanAt_addr]
        simp [spanAt, List.getElem?_eq_getElem h0, hK]
      have hadj : (loopPrimeGraph (spanTree (top hn D))).Adj (lp hn Q) (lp hn K) := by
        rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
        refine ⟨fun h => ?_, Or.inl (Or.inr (Or.inl haddr))⟩
        have := congrArg (fun u : LoopPrimePoint _ => u.val.1.length) h
        simp only [lp, haddr, List.length_append, List.length_singleton] at this
        omega
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have h2 := (loopPrimeGraph_connected (spanTree (top hn D))).dist_triangle
        (u := lp hn Q) (v := lp hn K) (w := lp hn (psi hn x))
      refine ⟨x, ?_⟩
      rw [haddr, List.length_append, List.length_singleton] at hx
      omega
    · have hw1 : (hi Q).val = (lo Q).val + 1 := by
        have := Fin.lt_def.mp (span_lo_lt_hi Q)
        unfold width at hQ
        omega
      have hlt : (lo Q).val < n := by have := (hi Q).isLt; omega
      have hpsi : psi hn (lo Q) = Q := by
        unfold psi
        rw [dite_eq_left hlt]
        exact span_ext' rfl (Fin.ext (by rw [hi_unitSpan'_val, hw1]))
      refine ⟨lo Q, ?_⟩
      rw [hpsi, SimpleGraph.dist_self, zero_add]
      exact PlaneTree.vertex_length_le_treeHeight (addr hn Q).2

/-! ### The Gromov–Hausdorff estimate -/

theorem ghDist_dissection_loopPrime_le :
    letI := (dissection_connected (D := D) hn).metricSpace
    GromovHausdorff.ghDist (Fin (n + 1)) (LoopPrimePoint (spanTree (top hn D))) ≤
      3 * ((spanTree (top hn D)).treeHeight : ℝ) + 1 := by
  let _ := (dissection_connected (D := D) hn).metricSpace
  set H := ((spanTree (top hn D)).treeHeight : ℝ) with hH
  have key := GromovHausdorff.ghDist_le_of_approx_subsets (X := Fin (n + 1))
    (Y := LoopPrimePoint (spanTree (top hn D))) (s := Set.univ)
    (fun v => lp hn (psi hn (v.1 - 1))) (ε₁ := 0) (ε₂ := 4 * H + 1) (ε₃ := H)
    (fun v => ⟨v, Set.mem_univ v, by simp⟩)
    (fun u => by
      obtain ⟨x, hx⟩ := exists_near (D := D) hn (topVertexEquiv hn D u.val)
      refine ⟨⟨cutVertex x, Set.mem_univ _⟩, ?_⟩
      have hc : cutVertex x - 1 = x := add_sub_cancel_right x 1
      simp only [hc]
      rw [lp_val] at hx
      rw [dist_loopPrime_eq, hH]
      exact_mod_cast (Nat.le_add_right _ _).trans hx)
    (fun a b => by
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      have h1 := dist_le_loop (D := D) hn (a - 1) (b - 1)
      have h2 := loop_le_dist (D := D) hn (a - 1) (b - 1)
      rw [cutVertex_sub_one, cutVertex_sub_one] at h1 h2
      change |((dissectionGraph D).dist a b : ℝ) -
        ((loopPrimeGraph (spanTree (top hn D))).dist (lp hn (psi hn (a - 1)))
          (lp hn (psi hn (b - 1))) : ℝ)| ≤ 4 * H + 1
      rw [abs_le, hH]
      constructor
      · have : ((loopPrimeGraph (spanTree (top hn D))).dist (lp hn (psi hn (a - 1)))
            (lp hn (psi hn (b - 1))) : ℝ) ≤ ((dissectionGraph D).dist a b : ℝ) +
              4 * ((spanTree (top hn D)).treeHeight : ℝ) := by exact_mod_cast h2
        linarith
      · have : ((dissectionGraph D).dist a b : ℝ) ≤
            ((loopPrimeGraph (spanTree (top hn D))).dist (lp hn (psi hn (a - 1)))
              (lp hn (psi hn (b - 1))) : ℝ) + 1 := by exact_mod_cast h1
        have : (0 : ℝ) ≤ (spanTree (top hn D)).treeHeight := Nat.cast_nonneg _
        linarith)
  have hH0 : 0 ≤ H := Nat.cast_nonneg _
  linarith

/-! ### Packaging: the dissection against the looptree of its dual tree -/

theorem spanTree_top_eq_dualTree : spanTree (top hn D) = dualTree hn D :=
  eq_dualTree_of_isFaceSuccessorDual hn (spanTree_orderedFaceDual hn D)

theorem toGHSpace_scaledMetric_mul {X : Type} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (c d : Set.Ioi (0 : ℝ)) :
    GromovHausdorff.toGHSpace (BGW.MetricMeasure.ScaledMetric c
      (BGW.MetricMeasure.ScaledMetric d X)) =
      GromovHausdorff.toGHSpace
        (BGW.MetricMeasure.ScaledMetric ⟨(c : ℝ) * d, Set.mem_Ioi.mpr (mul_pos c.2 d.2)⟩ X) := by
  open BGW.MetricMeasure in
  apply GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  let e : ScaledMetric c (ScaledMetric d X) ≃ᵢ
      ScaledMetric ⟨(c : ℝ) * d, Set.mem_Ioi.mpr (mul_pos c.2 d.2)⟩ X :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        change dist (ScaledMetric.toScaled ⟨(c : ℝ) * d, Set.mem_Ioi.mpr (mul_pos c.2 d.2)⟩
          (ScaledMetric.ofScaled d (ScaledMetric.ofScaled c x)))
          (ScaledMetric.toScaled ⟨(c : ℝ) * d, Set.mem_Ioi.mpr (mul_pos c.2 d.2)⟩
            (ScaledMetric.ofScaled d (ScaledMetric.ofScaled c y))) =
          dist (ScaledMetric.toScaled c (ScaledMetric.toScaled d
            (ScaledMetric.ofScaled d (ScaledMetric.ofScaled c x))))
          (ScaledMetric.toScaled c (ScaledMetric.toScaled d
            (ScaledMetric.ofScaled d (ScaledMetric.ofScaled c y))))
        rw [ScaledMetric.dist_toScaled, ScaledMetric.dist_toScaled,
          ScaledMetric.dist_toScaled, mul_assoc] }
  exact ⟨e⟩

/-- The scaled dissection is within `c (3 H + 1)` of the scaled `Loop′` of its dual tree, in the
Gromov–Hausdorff distance, where `H` is the height of the dual tree. -/
theorem dist_dissectionGH_le (c : Set.Ioi (0 : ℝ)) :
    dist (dissectionGH D c)
      (GromovHausdorff.toGHSpace (BGW.MetricMeasure.ScaledMetric c
        (LoopPrimePoint (dualTree hn D)))) ≤
      (c : ℝ) * (3 * ((dualTree hn D).treeHeight : ℝ) + 1) := by
  rw [dissectionGH, dite_eq_left (dissection_connected (D := D) hn), ← spanTree_top_eq_dualTree hn]
  let _ := (dissection_connected (D := D) hn).metricSpace
  change GromovHausdorff.ghDist (BGW.MetricMeasure.ScaledMetric c (Fin (n + 1)))
    (BGW.MetricMeasure.ScaledMetric c (LoopPrimePoint (spanTree (top hn D)))) ≤ _
  refine (BGW.Looptrees.BrownianLooptreeGluing.ghDist_scaled_le c).trans ?_
  exact mul_le_mul_of_nonneg_left (ghDist_dissection_loopPrime_le hn) c.2.le

end Looptrees.Proofs.Corollary1_3
