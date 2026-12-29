// C++17, portable to GCC and Clang. Build without -DNDEBUG.
// Vertices are integers. X and Y in the paper refer to the current induced domain.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error "Make sure assertions are enabled."
#endif
using Mask = std::uint64_t;
using Count = std::uint64_t;
Mask bit(int i) {return Mask(1)<<i;}
Mask first(int n) {return bit(n)-1;}
int take(Mask &m) {assert(m); int i=__builtin_ctzll(m); m&=m-1; return i;}
int size(Mask m) {return __builtin_popcountll(m);}
struct Graph {
    std::array<Mask,64> nb{};
    void edge(int u,int v) {assert(u!=v); nb[u]|=bit(v); nb[v]|=bit(u);}
    void add(int v,Mask neighbors) {
        while(neighbors) edge(v,take(neighbors));
    }
};
// Enumerate the vertices of a square, then test for an outside distinguisher.
bool square(const Graph &g,Mask dom,int s,int a) {
    if(!(g.nb[s]&bit(a))) return false;
    Mask rs=dom&g.nb[a]&~(bit(s)|g.nb[s]);
    while(rs) {
        int r=take(rs);
        Mask bs=dom&g.nb[s]&g.nb[r]&~(bit(a)|g.nb[a]);
        while(bs) {
            int b=take(bs);
            if(dom&g.nb[s]&~(g.nb[r]|bit(a)|bit(b)|bit(s)|bit(r))) return true;
        }
    }
    return false;
}
bool claw(const Graph &g,Mask dom,int t) {
    Mask us=g.nb[t]&dom;
    while(us) {
        int u=take(us); Mask vs=us&~g.nb[u];
        while(vs) {int v=take(vs); if(vs&~g.nb[v]) return true;}
    }
    return false;
}
enum Outcome {reject, t_marker, two_diffs, split_head, continuation};
// Classify the implication by its first failed guard, or test all continuations.
// Head uniqueness is checked per marker and outgoing steps per start vertex.
Outcome outcome(const Graph &g,Mask dom,int s,int a,int t,bool unique=true) {
    Mask Y=g.nb[s]&g.nb[a]&dom, X=dom&~Y;
    if(g.nb[t]&Y) return t_marker;
    for(Mask us=X;us;) {
        int u=take(us);
        for(Mask vs=us&g.nb[u];vs;) {
            int v=take(vs);
            if(size((g.nb[u]^g.nb[v])&Y)>1) return two_diffs;
        }
    }
    Mask heads=0,starts=0;
    for(Mask ys=Y;ys;) {
        int y=take(ys); Mask hy=0;
        for(Mask us=g.nb[y]&X;us;) {
            int u=take(us); Mask vs=g.nb[u]&X&~g.nb[y];
            if(vs) {hy|=vs; starts|=bit(u);}
        }
        if(unique && size(hy)>1) return split_head;
        heads|=hy;
    }
    return ((starts&bit(s)) && !(heads&~(starts|bit(t)))) ? continuation : reject;
}
bool phi(const Graph &g,Mask dom,int *pinCount=nullptr,bool unique=true) {
    bool found=false;
    for(Mask ss=dom;ss;) {
        int s=take(ss);
        for(Mask as=g.nb[s]&dom;as;) {
            int a=take(as);
            if(!square(g,dom,s,a)) continue;
            for(Mask ts=dom&~(bit(s)|bit(a)|g.nb[s]|g.nb[a]);ts;) {
                int t=take(ts); if(!claw(g,dom,t)) continue;
                if(pinCount) ++*pinCount;
                if(outcome(g,dom,s,a,t,unique)!=reject) {found=true; if(!pinCount) return true;}
            }
        }
    }
    return found;
}
// x1,..,xn = 0,..,n-1. a,r,b,d,e = n,..,n+4. y_i = n+4+i.
Graph family(int n) {
    Graph g;
    for(int i=1;i<n;i++) g.edge(i-1,i);
    g.edge(0,n);g.edge(0,n+2);g.edge(n+1,n);g.edge(n+1,n+2);
    g.edge(n-1,n+3);g.edge(n-1,n+4);
    for(int i=1;i<n;i++) {
        int y=n+4+i;g.add(y,first(i)|(Mask(7)<<n));
        for(int j=1;j<i;j++) g.edge(y,n+4+j);
    }
    return g;
}
void widths(const Graph &g,int n) {
    int m=2*n+4;
    Graph lcw;
    Mask labels[3]={},added=0;
    auto put=[&](int v,int label){
        assert(!(added&bit(v)));added|=bit(v);labels[label]|=bit(v);
    };
    auto join=[&](int a,int b){
        assert(a!=b);
        for(Mask vs=labels[a];vs;) lcw.add(take(vs),labels[b]);
    };
    auto relabel=[&](int a,int b){assert(a!=b);labels[b]|=labels[a];labels[a]=0;};
    put(n+1,0);put(0,1);put(n,2);put(n+2,2);
    join(2,0);join(2,1);relabel(2,0);
    for(int i=1;i<n;i++) {
        put(n+4+i,2);join(2,0);join(2,1);relabel(2,0);
        put(i,2);join(2,1);relabel(1,0);relabel(2,1);
    }
    put(n+3,2);put(n+4,2);join(2,1);
    assert(added==first(m)&&lcw.nb==g.nb);
    std::vector<Mask> parts(m);
    for(int i=0;i<m;i++) parts[i]=bit(i);
    int peak=0,mergers=0;
    auto merge=[&](int i,int j){
        assert(i!=j && parts[i] && parts[j]); ++mergers;
        parts[i]|=parts[j];parts[j]=0;
        for(auto p:parts) if(p) {
            int red=0;
            for(auto q:parts) if(q && p!=q) {
                bool yes=false,no=false;
                for(Mask vs=p;vs;) {
                    int v=take(vs);
                    yes|=bool(g.nb[v]&q);no|=bool(~g.nb[v]&q);
                }
                red+=yes && no;
            }
            assert(red<=1);peak=std::max(peak,red);
        }
    };
    merge(n+3,n+4);merge(n,n+2);merge(0,n+1);merge(0,n);
    for(int i=1;i<n;i++) {merge(0,n+4+i);merge(0,i);}
    merge(0,n+3);
    assert(peak==1 && mergers==m-1 && parts[0]==first(m));
    int path[4]={n,0,1,2};
    for(int i=0;i<4;i++) for(int j=0;j<i;j++)
        assert(bool(g.nb[path[i]]&bit(path[j]))==(i-j==1));
}
void extension_counts(int n,int add) {
    Graph base=family(n);
    int m=2*n+4, edges=m*add+(add==2);
    Count classes[5]={};
    for(Mask e=0;e<bit(edges);e++) {
        Graph g=base;g.add(m,e&first(m));
        if(add==2) g.add(m+1,e>>m);
        // Keep the original witnesses. Passing this stronger check implies Phi.
        Mask V=first(m+add);
        assert(square(g,V,0,n)&&claw(g,V,n-1));
        assert(!(g.nb[n-1]&(bit(0)|bit(n))));
        ++classes[outcome(g,V,0,n,n-1)];
    }
    assert(!classes[reject]);
    std::cout<<"    {\"n\":"<<n<<",\"added\":"<<add<<",\"tested\":"<<bit(edges)
             <<",\"reject\":"<<classes[0]<<",\"marker_at_t\":"<<classes[1]
             <<",\"multiple_differences\":"<<classes[2]<<",\"multiple_heads\":"<<classes[3]
             <<",\"continuation\":"<<classes[4]<<"}";
}
int main() {
    for(int n=3;n<=29;n++) {
        Graph g=family(n);int pins=0;
        assert(phi(g,first(2*n+4),&pins)&&pins==2); widths(g,n);
    }
    std::cout<<"{\n  \"width_certificates_and_two_pins\": {\"n_min\":3,\"n_max\":29},\n";
    std::cout<<"  \"full_formula_proper_restrictions_rejected\": {";
    for(int n=3;n<=8;n++) {
        Graph g=family(n);Mask V=first(2*n+4);
        for(Mask d=0;d<V;d++) assert(!phi(g,d));
        if(n>3)std::cout<<",";
        std::cout<<"\""<<n<<"\":"<<V;
    }
    std::cout<<"},\n  \"extensions_at_fixed_pin\": [\n";
    for(int n=3;n<=8;n++) {extension_counts(n,1);std::cout<<",\n";}
    extension_counts(3,2);
    std::cout<<"\n  ],\n";
    // Deliberately disable uniqueness. The new vertex loses no marker but
    // receives an incoming step from x1 by losing y1. This breaks B.
    Graph mutant=family(3);mutant.add(10,bit(0)|bit(9));
    assert(outcome(mutant,first(11),0,3,2)==split_head);
    assert(outcome(mutant,first(11),0,3,2,false)==reject);
    assert(phi(family(3),first(10),nullptr,false));
    assert(!phi(mutant,first(11),nullptr,false));
    assert(phi(mutant,first(11)));
    std::cout<<"  \"without_head_uniqueness_control\": \"fails_as_expected\",\n";
    // All labelled graphs on seven vertices, independent of the family.
    // Test every one-vertex extension of each positive graph.
    Count models=0,extensions=0;
    for(Mask e=0;e<bit(21);e++) {
        Graph g; int k=0;
        for(int i=1;i<7;i++)for(int j=0;j<i;j++) if(e&bit(k++))g.edge(i,j);
        if(!phi(g,first(7)))continue;
        ++models;
        for(Mask extra=0;extra<bit(7);extra++) {
            Graph h=g;h.add(7,extra);assert(phi(h,first(8)));++extensions;
        }
    }
    std::cout<<"  \"all_labeled_graphs_order_7\": {\"tested\":"<<bit(21)<<",\"models\":"<<models
             <<",\"one_vertex_extensions_of_models_accepted\":"<<extensions<<"}\n}\n";
}
