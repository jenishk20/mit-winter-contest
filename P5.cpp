#include <algorithm>
#include <bits/stdc++.h>
#include <ext/pb_ds/assoc_container.hpp>
#include <ext/pb_ds/tree_policy.hpp>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;

#define ff first
#define ss second
#define int long long
#define ll long long
#define ld long double

#define pqb priority_queue<int>
#define pqs priority_queue<int, vi, greater<int>>
#define all(a) (a).begin(), (a).end()
#define pb push_back

#define pi 3.1415926535
#define light                                                                  \
  ios_base::sync_with_stdio(false);                                            \
  cin.tie(NULL);                                                               \
  cout.tie(NULL)

using vi = vector<int>;
using vvi = vector<vi>;
using vvvi = vector<vvi>;
using mii = map<int, int>;
using pii = pair<int, int>;

typedef __gnu_pbds::tree<int, __gnu_pbds::null_type, less<int>,
                         __gnu_pbds::rb_tree_tag,
                         __gnu_pbds::tree_order_statistics_node_update>
    ordered_set;
typedef __gnu_pbds::tree<pair<int, int>, __gnu_pbds::null_type,
                         less<pair<int, int>>, __gnu_pbds::rb_tree_tag,
                         __gnu_pbds::tree_order_statistics_node_update>
    ordered_set_pair;
#define MAX 100000
long long mod = 1e9 + 7;
void io() {
#ifndef ONLINE_JUDGE
  freopen("input.txt", "r", stdin);
  freopen("output.txt", "w", stdout);
#endif
}

bool f(int x, int y) { return x > y; }

int modMul(int a, int b) { return (a % mod * b % mod) % mod; }

int powMod(int a, int b) {
  int res = 1;
  while (b) {
    if (b & 1) {
      res = (res * a) % mod;
      b--;
    } else {
      a = (a * a) % mod;
      b /= 2;
    }
  }
  return res % mod;
}
int inverseMod(int a) { return powMod(a, mod - 2); }

int dx[4] = {-1, 0, 1, 0};
int dy[4] = {0, 1, 0, -1};
int recur(vi a, map<vector<int>, int> &ma) {
  int sz = a.size();
  if (sz == 1) {
    return a[0];
  }

  if (ma.find(a) != ma.end()) {
    return ma[a];
  }

  vi temp = a;
  vi temp2, temp3;
  for (int i = 0; i < sz - 1; i++) {
    temp2.pb(a[i + 1] - a[i]);
  }
  int op1 = recur(temp2, ma);
  reverse(all(temp));
  for (int i = 0; i < sz - 1; i++) {
    temp3.pb(temp[i + 1] - temp[i]);
  }

  int op2 = recur(temp3, ma);
  return ma[a] = max(op1, op2);
}

int gcd(int a, int b) {

  if (b == 0)
    return a;
  return gcd(b, a % b);
}

int calc(string &temp) {
  int c1 = 0;
  int c2 = 0;
  for (auto it : temp) {
    if (it == '1')
      c1++;
    else
      c2++;
  }
  return abs(c1 - c2);
}

int countPairs(vector<pii> ve) {
  int sz = ve.size();
  int i, j;

  int cnt = 0;

  for (i = 0; i < sz; i++) {
    for (j = i + 1; j < sz; j++) {
      int manx = abs(ve[i].ff - ve[j].ff) + abs(ve[i].ss - ve[j].ss);
      int euc = sqrt((ve[i].ff - ve[j].ff) * (ve[i].ff - ve[j].ff) +
                     (ve[i].ss - ve[j].ss) * (ve[i].ss - ve[j].ss));
      if (manx == euc)
        cnt++;
    }
  }
  return cnt;
}

int findNearestI(int k) {
  int i = (1 + sqrt(1 + 4 * k)) / 2;

  while (i * (i - 1) > k) {
    i--;
  }

  return i;
}

int lcm(int a, int b, int c) {

  int ab = __gcd(a, b);
  int lcmab = a * b / ab;

  int abc = lcmab * c;
  return abc / (__gcd(lcmab, c));
}

bool canCheck(int sqSize, int w, int h, int n) {

  int rows = sqSize / h;
  int cols = sqSize / w;

  // cout<<sqSize<<" "<<rows<<" "<<cols<<" "<<n<<endl;
  int temp = ceil((double)n / cols);
  return cols > 0 and rows >= temp;
}

bool check(int mid, int n, int m, int k) {

  int total = 0;

  if (m % (mid + 1) == 0) {
    total += (m / (mid + 1)) * mid;
  } else {
    total += (m / (mid + 1)) * mid + m % (mid + 1);
  }
  int tt = total * n;
  return tt >= k;
}

ld findMaxSum(vector<ld> &transformed, int n, int d) {

  vector<ld> pfx(n);
  pfx[0] = transformed[0];
  int i;
  for (i = 1; i < n; i++) {
    pfx[i] = transformed[i] + pfx[i - 1];
  }

  ld minSoFar = 0;
  ld ans = -1e9;

  for (i = d - 1; i < n; i++) {
    ld bestEndingHere = pfx[i] - minSoFar;
    ans = max(ans, bestEndingHere);
    minSoFar = min(minSoFar, pfx[i - d + 1]);
  }
  return ans;
}
bool check(ld mid, vector<ld> &a, int d, int n) {

  vector<ld> transformed(n, 0);
  int i;

  for (i = 0; i < n; i++) {
    transformed[i] = a[i] - mid;
  }

  ld maxSubArraySum = findMaxSum(transformed, n, d);
  return maxSubArraySum >= 0;
}

pii findMaxSumArray(vector<ld> &transformed, int n, int d) {

  vector<ld> pfx(n);
  pfx[0] = transformed[0];
  int i;
  for (i = 1; i < n; i++) {
    pfx[i] = transformed[i] + pfx[i - 1];
  }

  ld minSoFar = 0;
  ld ans = -1e18;
  int left = -1;

  for (i = d - 1; i < n; i++) {
    ld bestEndingHere = pfx[i] - minSoFar;
    ans = max(ans, bestEndingHere);
    if (ans >= 0) {
      return {left + 1, i};
    }
    if (minSoFar > pfx[i - d + 1]) {
      minSoFar = pfx[i - d + 1];
      left = i - d + 1;
    }
  }
  return {-1, -1};
}

pii reconstruct(ld ans, vector<ld> &a, int d, int n) {

  vector<ld> transformed(n, 0);
  int i;

  for (i = 0; i < n; i++) {
    transformed[i] = a[i] - ans;
  }

  return findMaxSumArray(transformed, n, d);
}

class RollingHash {
public:
  const int base1 = 29;
  const int base2 = 31;
  const int mod = 1e9 + 7;
  vector<pair<int, int>> pfxHash;
  vector<pair<int, int>> powers;

  RollingHash(string s) {
    int n = s.size();
    pfxHash.resize(n + 1, {0, 0});
    powers.resize(n + 1, {1, 1});

    for (int i = 0; i < n; i++) {
      pfxHash[i + 1].first =
          ((pfxHash[i].first * 1ll * base1) % mod + s[i] - 'a' + 1) % mod;
      pfxHash[i + 1].second =
          ((pfxHash[i].second * 1ll * base2) % mod + s[i] - 'a' + 1) % mod;
      powers[i + 1].first = (powers[i].first * 1ll * base1) % mod;
      powers[i + 1].second = (powers[i].second * 1ll * base2) % mod;
    }
  }

  pair<int, int> getHash(int l, int r) {
    l++, r++;
    int right = pfxHash[r].first;
    int left = (pfxHash[l - 1].first * 1ll * powers[r - l + 1].first) % mod;

    int right1 = pfxHash[r].second;
    int left1 = (pfxHash[l - 1].second * 1ll * powers[r - l + 1].second) % mod;
    return {(right - left + mod) % mod, (right1 - left1 + mod) % mod};
  }
};

int check(int mid, vi &a, int req) {

  int n = a.size();
  vi pfxXor(n), pfxSum(n, 0);
  pfxSum[0] = a[0];
  pfxXor[0] = a[0];

  for (int i = 1; i < n; i++) {
    pfxXor[i] = a[i] ^ pfxXor[i - 1];
    pfxSum[i] = a[i] + pfxSum[i - 1];
  }

  int sumTillNow = pfxSum[mid - 1];
  int xorTillNow = pfxXor[mid - 1];
  // cout<<"MID IS "<<mid<<endl;

  for (int i = mid - 1; i < n; i++) {

    if (i >= mid) {
      sumTillNow = pfxSum[i] - pfxSum[i - mid];
      xorTillNow = pfxXor[i] ^ pfxXor[i - mid];
    }
    // cout<<i<<" "<<sumTillNow<<" "<<xorTillNow<<endl;
    if (sumTillNow == xorTillNow + req) {
      return i - mid + 1;
    }
    // cout<<"HERE "<<mid<<" "<<i<<" "<<sumTillNow<<" "<<xorTillNow<<endl;
  }
  // cout<<endl;
  return -1;
}

int dp[101][200001];
int recur(int idx, int valueRem, vi &weight, vi &value) {

  if (valueRem == 0)
    return 0;
  if (idx < 0)
    return 2e9;

  int op1 = 1e9, op2 = 1e9;
  if (dp[idx][valueRem] != -1)
    return dp[idx][valueRem];

  if (value[idx] <= valueRem) {
    op1 = weight[idx] + recur(idx - 1, valueRem - value[idx], weight, value);
    op2 = recur(idx - 1, valueRem, weight, value);
  } else {
    op2 = recur(idx - 1, valueRem, weight, value);
  }
  return dp[idx][valueRem] = min(op1, op2);
}

void update(int nodeIdx, int st, int en, int val, int freq, vi &segTree) {
  if (st == en) {
    segTree[nodeIdx] += freq;
    return;
  }

  int mid = (st + en) / 2;
  if (st <= val and val <= mid) {
    update(2 * nodeIdx + 1, st, mid, val, freq, segTree);
  } else {
    update(2 * nodeIdx + 2, mid + 1, en, val, freq, segTree);
  }
  segTree[nodeIdx] = segTree[2 * nodeIdx + 1] + segTree[2 * nodeIdx + 2];
}

int query(int nodeIdx, int nodeSt, int nodeEn, int rl, int rr, vi &segTree) {
  if (rr < nodeSt || rl > nodeEn) {
    return 0;
  }

  if (nodeSt >= rl and nodeEn <= rr) {
    return segTree[nodeIdx];
  }
  // cout<<nodeIdx<<" "<<nodeSt<<" "<<nodeEn<<endl;

  int mid = (nodeSt + nodeEn) / 2;
  int p1 = query(2 * nodeIdx + 1, nodeSt, mid, rl, rr, segTree);
  int p2 = query(2 * nodeIdx + 2, mid + 1, nodeEn, rl, rr, segTree);

  return p1 + p2;
}

int lcm(int x, int y) { return (x * 1ll * y) / (__gcd(x, y)); }

bool isPrime(int x) {
  for (int i = 2; i * i <= x; i++) {
    if (x % i == 0)
      return false;
  }
  return true;
}

struct Node {
  int idx;
  int data;
  bool active = true;
};

void buildXeniaTree(int nodeIdx, int nodeSt, int nodeEn, vi &segTree, vi &a,
                    int height) {

  if (nodeSt == nodeEn) {
    segTree[nodeIdx] = a[nodeSt];
    // cout<<nodeIdx<<" "<<nodeSt<<endl;
    return;
  }

  int mid = (nodeSt + nodeEn) / 2;
  buildXeniaTree(2 * nodeIdx + 1, nodeSt, mid, segTree, a, height - 1);
  buildXeniaTree(2 * nodeIdx + 2, mid + 1, nodeEn, segTree, a, height - 1);

  if (height & 1)
    segTree[nodeIdx] = segTree[2 * nodeIdx + 1] | segTree[2 * nodeIdx + 2];
  else
    segTree[nodeIdx] = segTree[2 * nodeIdx + 1] ^ segTree[2 * nodeIdx + 2];
}

void updateXeniaTree(int idxToUpdate, int nodeIdx, int nodeSt, int nodeEn,
                     vi &segTree, vi &a, int height, int val) {

  if (nodeSt == nodeEn) {
    a[idxToUpdate] = val;
    segTree[nodeIdx] = val;
    return;
  }

  int mid = (nodeSt + nodeEn) / 2;

  if (idxToUpdate <= mid) {
    updateXeniaTree(idxToUpdate, 2 * nodeIdx + 1, nodeSt, mid, segTree, a,
                    height - 1, val);
  } else {
    updateXeniaTree(idxToUpdate, 2 * nodeIdx + 2, mid + 1, nodeEn, segTree, a,
                    height - 1, val);
  }

  if (height & 1)
    segTree[nodeIdx] = segTree[2 * nodeIdx + 1] | segTree[2 * nodeIdx + 2];
  else
    segTree[nodeIdx] = segTree[2 * nodeIdx + 1] ^ segTree[2 * nodeIdx + 2];
}

void dfs(int node, int parent, vi graph[], vi &vis, vi &res) {

  vis[node] = 1;
  res.pb(node);

  // cout<<node<<endl;
  for (auto &it : graph[node]) {
    if (!vis[it] and it != parent) {
      dfs(it, node, graph, vis, res);
    }
  }
}

int query(int i, int j) {
  cout << "? " << i << " " << j << endl;
  int x;
  cin >> x;

  return x;
}

void solve(int tt) {

  int n;
  cin >> n;

  vi a(n + 1);
  int i;

  for (i = 1; i <= n - 2; i += 3) {

    int first = query(i, i + 1);
    int second = query(i, i + 2);

    a[i] = __gcd(first, second);
    a[i + 1] = first / a[i];
    a[i + 2] = second / a[i];
  }

  if (n % 3 == 1) {
    int x = query(n, 1);
    a[n] = x / a[1];
  }

  if (n % 3 == 2) {
    int x1 = query(n, n - 1);
    int x2 = query(n, n - 2);
    a[n] = __gcd(x1, x2);
    a[n - 1] = x1 / a[n];
    a[n - 2] = x2 / a[n];
  }

  cout << "! ";
  for (i = 1; i <= n; i++) {
    cout << a[i] << " ";
  }

  cout << endl;
}
int32_t main() {

  // io();
  light;
  int tc = 1;
  int tt = 1;
  cin >> tc;
  while (tc--) {
    solve(tt++);
  }
}