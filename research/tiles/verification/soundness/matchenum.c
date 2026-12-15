/* Tier-2 check of the COUNTING in Section 6.1 (assumes only Facts 1-3 of the note, which are generic).
 * By Facts 1-3 a solution of I(G) determines, for every edge e=uv, one of the three perfect matchings of
 * N(f_e)={A_u,B_u,A_v,B_v}: 0 idle {A_uB_u, A_vB_v}; 1 parallel {A_uA_v, B_uB_v}; 2 crossed {A_uB_v, B_uA_v};
 * P = the 3 forced pairs per vertex + the pairs of the chosen matchings, and the solution is an Eulerian trail of P.
 * This program enumerates ALL 3^m choices, builds P explicitly as a 0/1 adjacency matrix (no degree formula used),
 * and tests "P is connected and has <= 2 odd-degree tiles".  For every choice passing the test it checks that
 * H = {edges with choice != 0} is connected, spanning, with all degrees even and >= 2.
 * Input: n m, then m lines u v.   Output: counts. */
#include <stdio.h>
#include <string.h>
int n,m,eu[64],ev[64],ch[64]; static unsigned char adj[64][64];
long long total=0, euler=0, bad=0;
int find(int*p,int x){while(p[x]!=x)x=p[x];return x;}
void leaf(void){
    total++;
    int N=3*n; memset(adj,0,sizeof(adj));
    #define E(a,b) do{adj[a][b]=1;adj[b][a]=1;}while(0)
    for(int v=0;v<n;v++){E(3*v,3*v+1);E(3*v,3*v+2);E(3*v+1,3*v+2);}
    for(int k=0;k<m;k++){int u=eu[k],v=ev[k]; if(ch[k]==1){E(3*u,3*v);E(3*u+1,3*v+1);} else if(ch[k]==2){E(3*u,3*v+1);E(3*u+1,3*v);} }
    int odd=0,par[64]; for(int i=0;i<N;i++)par[i]=i;
    for(int i=0;i<N;i++){int d=0; for(int j=0;j<N;j++) if(adj[i][j]){d++; int a=find(par,i),b=find(par,j); if(a!=b)par[a]=b;} if(d&1)odd++;}
    if(odd>2) return;
    for(int i=1;i<N;i++) if(find(par,i)!=find(par,0)) return;
    euler++;
    int deg[32]={0},hp[32]; for(int v=0;v<n;v++)hp[v]=v;
    for(int k=0;k<m;k++) if(ch[k]){deg[eu[k]]++;deg[ev[k]]++; int a=find(hp,eu[k]),b=find(hp,ev[k]); if(a!=b)hp[a]=b;}
    int ok=1; for(int v=0;v<n;v++){ if(deg[v]<2||deg[v]%2) ok=0; if(find(hp,v)!=find(hp,0)) ok=0; }
    if(!ok){bad++; if(bad<=5){printf("COUNTEREXAMPLE choice:"); for(int k=0;k<m;k++)printf(" %d",ch[k]); printf("\n");}}
}
void rec(int k){ if(k==m){leaf();return;} for(int c=0;c<3;c++){ch[k]=c;rec(k+1);} }
int main(){ scanf("%d %d",&n,&m); for(int k=0;k<m;k++)scanf("%d %d",&eu[k],&ev[k]); rec(0);
    printf("assignments=%lld euler_feasible_P=%lld violating_6.1=%lld\n",total,euler,bad); return 0; }
