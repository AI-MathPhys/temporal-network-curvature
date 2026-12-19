import numpy as np
from temporal_curvature.strict_dense import compact, dense_dmp, dense_exact
from temporal_curvature.strict_sparse import pair_slots, sparse_dmp
from temporal_curvature.strict_time import exact_twohop_and_bounds_strict, temporal_dmp_si_strict


def compare(t,ptr,flat,n,source,p):
    args=(t,ptr,flat,n,t[-1],source,p,10**9)
    f,r,m=compact(flat,n)
    sub=(t,ptr,f,m,t[-1],r[source],p,10**9)
    np.testing.assert_allclose(dense_exact(*sub),exact_twohop_and_bounds_strict(*args),rtol=2e-11,atol=2e-10)
    expected=temporal_dmp_si_strict(*args)
    np.testing.assert_allclose(dense_dmp(*sub),expected,rtol=2e-11,atol=2e-10)
    np.testing.assert_allclose(sparse_dmp(*args,*pair_slots(ptr,flat,n)),expected,rtol=2e-11,atol=2e-10)


def test_compact():
    for seed in range(25):
        rng=np.random.default_rng(seed)
        n=1024 if seed==0 else 26
        events=[rng.choice(n,rng.integers(2,n),replace=False) for _ in range(4 if seed==0 else 40)]
        events=events+events[:2]
        for p in (.05,.2,.5):
            compare(np.arange(len(events),dtype=float)//2,np.r_[0,np.cumsum(list(map(len,events)))],
                    np.concatenate(events),n,events[0][0],p)
    compare(np.array([1.,2.,2.,3.]),np.array([0,2,6,9,12]),
            np.array([0,1,1,1,2,2,2,3,1,1,2,3]),4,0,.2)
    for times,reach in [([0.,0.],1.2),([0.,1.],1.24)]:
        args=(np.array(times),np.array([0,2,4]),np.array([0,1,1,2]),3,1.,0,.2,100)
        assert np.isclose(dense_dmp(*args),reach)
        assert np.isclose(dense_exact(*args)[5],reach)


def test_implicit_clique_law_and_timestamp_batching():
    """Compare full final-count distributions with independent pair indicators."""
    from temporal_curvature.strict_time import contagion_simple_strict
    events = [[0,1,2],[1,3],[0,2],[1,2,3,4],[2,4],[3,4,5]]
    times = np.array([0.,0.,1.,1.,1.,2.])
    flat = np.concatenate(events).astype(np.int64)
    ptr = np.r_[0,np.cumsum(list(map(len,events)))]
    reps = 20000
    for p in (.05,.2,.5):
        rng = np.random.default_rng(2048)
        state = np.zeros((reps,6),bool)
        state[:,0] = True
        for stamp in np.unique(times):
            before = state.copy()
            for e in np.flatnonzero(times==stamp):
                for u in events[e]:
                    for v in events[e]:
                        if u!=v:
                            state[:,v] |= before[:,u] & (rng.random(reps)<p)
        exact = np.bincount(state.sum(axis=1),minlength=7)/reps
        draws = [contagion_simple_strict(times,ptr,flat,6,p,2.,0,i) for i in range(reps)]
        observed = np.bincount(draws,minlength=7)/reps
        pooled = (exact+observed)/2
        assert np.all(np.abs(exact-observed) <= 6*np.sqrt(2*pooled*(1-pooled)/reps)+2/reps)


if __name__=="__main__":
    test_compact()
    print("Passed")
